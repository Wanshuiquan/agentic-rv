#![forbid(unsafe_code)]

//! Source index for the Lean-to-Verus compiler. Byte offsets point into the exact
//! UTF-8 input. Only item-level `verus!` macros are parsed as Rust items.

use std::{
    env, fs,
    io::{self, BufWriter, Write},
    path::Path,
    process::ExitCode,
};

use quote::ToTokens;
use serde::Serialize;
use verus_syn::{
    Attribute, FnMode, ImplItem, Item, Meta, Publish, ReturnType, Signature, Token, Visibility,
    punctuated::Punctuated, spanned::Spanned, token::Brace,
};

#[derive(Debug, Serialize)]
struct Declaration {
    module: String,
    module_path: Vec<String>,
    owner: String,
    trait_impl: Option<String>,
    name: String,
    kind: &'static str,
    verus: bool,
    external: bool,
    uninterp: bool,
    bodyless: bool,
    restricted: bool,
    private: bool,
    line: usize,
    sig_tokens: String,
    start: usize,
    sig_end: usize,
    body: usize,
    end: usize,
}

#[derive(Default)]
struct Context {
    module_path: Vec<String>,
    verus: bool,
    external: bool,
}

struct Index<'source> {
    source: &'source str,
    module: String,
    line_starts: Vec<usize>,
    prefix_bytes: usize,
    declarations: Vec<Declaration>,
}

fn index_file(source: &str, module: &str) -> verus_syn::Result<Vec<Declaration>> {
    let file = verus_syn::parse_file(source)?;
    // parse_file drops a BOM and the shebang before handing the input to
    // proc_macro2. The shebang span excludes the following newline.
    let prefix_bytes = if source.starts_with('\u{feff}') { 3 } else { 0 }
        + file.shebang.as_deref().map_or(0, str::len);
    let mut index = Index {
        source,
        module: module.to_owned(),
        line_starts: std::iter::once(0)
            .chain(source.match_indices('\n').map(|(byte, _)| byte + 1))
            .collect(),
        prefix_bytes,
        declarations: Vec::new(),
    };
    index.items(&file.items, &Context::default())?;
    Ok(index.declarations)
}

impl Index<'_> {
    fn items(&mut self, items: &[Item], context: &Context) -> verus_syn::Result<()> {
        for item in items {
            match item {
                Item::Fn(fun) => {
                    self.function(
                        Function {
                            owner: "",
                            trait_impl: None,
                            attrs: &fun.attrs,
                            vis: &fun.vis,
                            sig: &fun.sig,
                            braces: &fun.block.brace_token,
                            semi: fun.semi_token.as_ref(),
                        },
                        context,
                    )?;
                }
                Item::Impl(implementation) if !only_in_tests(&implementation.attrs) => {
                    let owner = implementation.self_ty.to_token_stream().to_string();
                    let trait_impl = implementation
                        .trait_
                        .as_ref()
                        .map(|(_, path, _)| path.to_token_stream().to_string());
                    let context = Context {
                        module_path: context.module_path.clone(),
                        external: context.external || has_external_attr(&implementation.attrs),
                        verus: context.verus,
                    };
                    for item in &implementation.items {
                        if let ImplItem::Fn(fun) = item {
                            self.function(
                                Function {
                                    owner: &owner,
                                    trait_impl: trait_impl.as_deref(),
                                    attrs: &fun.attrs,
                                    vis: &fun.vis,
                                    sig: &fun.sig,
                                    braces: &fun.block.brace_token,
                                    semi: fun.semi_token.as_ref(),
                                },
                                &context,
                            )?;
                        }
                    }
                }
                Item::Mod(submodule) if !only_in_tests(&submodule.attrs) => {
                    if let Some((_, items)) = &submodule.content {
                        let mut module_path = context.module_path.clone();
                        module_path.push(submodule.ident.to_string());
                        self.items(
                            items,
                            &Context {
                                module_path,
                                external: context.external || has_external_attr(&submodule.attrs),
                                verus: context.verus,
                            },
                        )?;
                    }
                }
                Item::Macro(mac)
                    if mac.ident.is_none()
                        && mac
                            .mac
                            .path
                            .segments
                            .last()
                            .is_some_and(|s| s.ident == "verus")
                        && !only_in_tests(&mac.attrs) =>
                {
                    let inner = verus_syn::parse2::<verus_syn::File>(mac.mac.tokens.clone())?;
                    self.items(
                        &inner.items,
                        &Context {
                            module_path: context.module_path.clone(),
                            external: context.external
                                || has_external_attr(&mac.attrs)
                                || has_external_attr(&inner.attrs),
                            verus: true,
                        },
                    )?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn function(&mut self, fun: Function<'_>, context: &Context) -> verus_syn::Result<()> {
        if only_in_tests(fun.attrs) {
            return Ok(());
        }
        let private = matches!(fun.vis, Visibility::Inherited);
        if private {
            // A private opaque bridge could otherwise evade the public census.
            if context.verus
                && matches!(fun.sig.mode, FnMode::Spec(_) | FnMode::SpecChecked(_))
                && (matches!(fun.sig.publish, Publish::Uninterp(_))
                    || fun.semi.is_some()
                    || context.external
                    || has_external_attr(fun.attrs))
            {
                return Err(verus_syn::Error::new(
                    fun.sig.ident.span(),
                    "private specification must have a checked body",
                ));
            }
            // Private lemmas do not get generated interfaces, but an assumed
            // lemma can still justify an arbitrary public postcondition.
            if context.verus
                && matches!(fun.sig.mode, FnMode::Proof(_) | FnMode::ProofAxiom(_))
                && (matches!(fun.sig.mode, FnMode::ProofAxiom(_))
                    || fun.semi.is_some()
                    || context.external
                    || has_external_attr(fun.attrs))
            {
                return Err(verus_syn::Error::new(
                    fun.sig.ident.span(),
                    "private proof must have a checked body",
                ));
            }
            // Include private executable helpers in the trust census. These
            // declarations must never become public replacement slots.
            if !context.verus || !matches!(fun.sig.mode, FnMode::Exec(_) | FnMode::Default) {
                return Ok(());
            }
        }
        let sig_end_span = if let Some(where_clause) = &fun.sig.generics.where_clause {
            where_clause.span()
        } else {
            match &fun.sig.output {
                ReturnType::Type(_, _, Some(named), _) => named.0.span.close(),
                ReturnType::Type(_, _, None, ty) => ty.span(),
                ReturnType::Default => fun.sig.paren_token.span.close(),
            }
        };
        let start_span = if private {
            fun.sig.span()
        } else {
            fun.vis.span()
        };
        let start = start_span.byte_range().start + self.prefix_bytes;
        let (body, end) = match fun.semi {
            Some(semi) => {
                let range = semi.span.byte_range();
                (range.start, range.end)
            }
            None => (
                fun.braces.span.open().byte_range().start,
                fun.braces.span.close().byte_range().end,
            ),
        };
        let sig_end = sig_end_span.byte_range().end + self.prefix_bytes;
        let sig_tokens = self
            .source
            .get(start..sig_end)
            .ok_or_else(|| verus_syn::Error::new(fun.sig.ident.span(), "invalid signature span"))?
            .parse::<proc_macro2::TokenStream>()
            .map_err(|error| {
                verus_syn::Error::new(fun.sig.ident.span(), format!("invalid signature: {error}"))
            })?
            .to_string();
        self.declarations.push(Declaration {
            module: self.module.clone(),
            module_path: context.module_path.clone(),
            owner: fun.owner.to_owned(),
            trait_impl: fun.trait_impl.map(str::to_owned),
            name: fun.sig.ident.to_string(),
            kind: match fun.sig.mode {
                FnMode::Spec(_) | FnMode::SpecChecked(_) => "spec",
                FnMode::Proof(_) | FnMode::ProofAxiom(_) => "proof",
                FnMode::Exec(_) | FnMode::Default => "exec",
            },
            verus: context.verus,
            external: context.external
                || has_external_attr(fun.attrs)
                || matches!(fun.sig.mode, FnMode::ProofAxiom(_)),
            uninterp: matches!(fun.sig.publish, Publish::Uninterp(_)),
            bodyless: fun.semi.is_some(),
            restricted: matches!(fun.vis, Visibility::Restricted(_)),
            private,
            line: self.line_starts.partition_point(|&offset| offset <= start),
            sig_tokens,
            start,
            sig_end,
            body: body + self.prefix_bytes,
            end: end + self.prefix_bytes,
        });
        Ok(())
    }
}

struct Function<'a> {
    owner: &'a str,
    trait_impl: Option<&'a str>,
    attrs: &'a [Attribute],
    vis: &'a Visibility,
    sig: &'a Signature,
    braces: &'a Brace,
    semi: Option<&'a Token![;]>,
}

fn arguments(list: &verus_syn::MetaList) -> Option<Punctuated<Meta, Token![,]>> {
    list.parse_args_with(Punctuated::parse_terminated).ok()
}

// Leave unrelated cfg conditions undecided. Exclude declarations only when
// the condition is known to be false if test is false.
fn cfg_without_tests(meta: &Meta) -> Option<bool> {
    if meta.path().is_ident("test") {
        return Some(false);
    }
    let Meta::List(list) = meta else {
        return None;
    };
    let args = arguments(list)?;
    if list.path.is_ident("not") {
        return match (args.len(), args.first()) {
            (1, Some(inner)) => cfg_without_tests(inner).map(|p| !p),
            _ => None,
        };
    }
    let stop = if list.path.is_ident("all") {
        false
    } else if list.path.is_ident("any") {
        true
    } else {
        return None;
    };
    let mut known = true;
    for arg in &args {
        match cfg_without_tests(arg) {
            Some(value) if value == stop => return Some(stop),
            Some(_) => {}
            None => known = false,
        }
    }
    known.then_some(!stop)
}

fn only_in_tests(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| {
        let Meta::List(list) = &attr.meta else {
            return false;
        };
        list.path.is_ident("cfg")
            && list
                .parse_args::<Meta>()
                .ok()
                .as_ref()
                .and_then(cfg_without_tests)
                == Some(false)
    })
}

fn is_external(meta: &Meta) -> bool {
    if let Meta::List(list) = meta
        && list.path.is_ident("cfg_attr")
        && let Some(args) = arguments(list)
    {
        let mut args = args.iter();
        return match args.next() {
            Some(condition) if cfg_without_tests(condition) == Some(false) => false,
            Some(_) => args.any(is_external),
            None => false,
        };
    }
    let path = meta.path();
    if path.segments.len() != 2 || path.segments[0].ident != "verifier" {
        return false;
    }
    let attr = &path.segments[1].ident;
    attr == "external" || attr == "external_body" || attr == "external_fn_specification"
}

fn has_external_attr(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| is_external(&attr.meta))
}

fn run() -> Result<(), String> {
    let paths = env::args_os().skip(1);
    let mut declarations = Vec::new();
    let mut found_file = false;
    for path in paths {
        found_file = true;
        let path = Path::new(&path);
        let source =
            fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))?;
        let module = path
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or_else(|| format!("invalid module path: {}", path.display()))?;
        let entries = index_file(&source, module).map_err(|error| {
            let at = error.span().start();
            format!(
                "{}:{}:{}: {}",
                path.display(),
                at.line,
                at.column + 1,
                error
            )
        })?;
        declarations.extend(entries);
    }
    if !found_file {
        return Err("usage: lean-verus-index FILE.rs [FILE.rs ...]".to_owned());
    }
    let mut out = BufWriter::new(io::stdout().lock());
    for declaration in declarations {
        serde_json::to_writer(&mut out, &declaration).map_err(|e| e.to_string())?;
        writeln!(out).map_err(|e| e.to_string())?;
    }
    out.flush().map_err(|e| e.to_string())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_exec_items_are_visible_to_the_trust_audit() {
        let rust = "fn unused() {} verus! {
            #[verifier::external_body]
            fn raw() -> u32 { 0 }
            fn checked() {}
            spec fn helper() -> bool { true }
            #[cfg(test)] fn fixture() {}
        }";
        let entries = index_file(rust, "model").unwrap();
        assert_eq!(entries.len(), 2);
        assert!(entries[0].private && entries[0].external);
        assert!(entries[1].private && !entries[1].external);
        assert_eq!(
            &rust[entries[0].start..entries[0].sig_end],
            "fn raw() -> u32"
        );
    }

    #[test]
    fn rejects_private_assumed_lemmas() {
        for source in [
            "verus! { axiom fn trusted(); }",
            "verus! { #[verifier::external_body] proof fn trusted() {} }",
            "verus! { #[cfg_attr(verus_keep_ghost, verifier::external)] proof fn trusted() {} }",
            "verus! { #[verifier::external] impl X { proof fn trusted() {} } }",
        ] {
            let error = index_file(source, "hidden").unwrap_err();
            assert!(error.to_string().contains("private proof"), "{error}");
        }
        let checked = "verus! { proof fn lemma() {} #[cfg(test)] axiom fn fixture(); }";
        assert!(index_file(checked, "helpers").unwrap().is_empty());
    }

    #[test]
    fn rejects_private_opaque_bridges() {
        for source in [
            "verus! { uninterp spec fn hidden() -> bool; }",
            "verus! { #[verifier::external_body] spec fn hidden() -> bool { true } }",
        ] {
            let error = index_file(source, "hidden").unwrap_err();
            assert!(error.to_string().contains("private specification"));
        }
    }

    #[test]
    fn exact_utf8_signature_and_body_spans_ignore_comments_and_strings() {
        let rust = r####"
// 中文 pub fn comment_stub() {}
const NOTE: &str = r###"verus! { pub spec fn lit_stub() -> bool { false } }"###;
pub fn ordinary() -> &'static str { "普通函数" }
verus! {
    impl 第一 {
        /// Before the signature.
        #[verifier::external_body]
        pub fn decide(&self, x: &ExactRat) -> (result: bool)
            requires x.wf(), // 测试
            ensures { let b = x.wf(); b == result },
        {
            let text = "}内层";
            true /* { */
        }
    }
    impl 第二 {
        pub open spec fn decide(&self, x: (int, int)) -> bool { x.0 == x.1 }
    }
    pub proof fn decide()
        ensures true,
    { }
    pub uninterp spec fn no_body(x: int) -> bool;
}
"####;
        let entries = index_file(rust, "fixture").unwrap();
        assert_eq!(
            entries.iter().map(|d| d.name.as_str()).collect::<Vec<_>>(),
            ["ordinary", "decide", "decide", "decide", "no_body"],
        );
        let ordinary = &entries[0];
        let exec = &entries[1];
        let spec = &entries[2];
        let proof = &entries[3];
        let bodyless = &entries[4];
        assert!(!ordinary.verus);
        assert!(exec.verus && exec.external);
        assert_eq!(exec.owner, "第一");
        assert_eq!(spec.owner, "第二");
        assert_eq!(proof.owner, "");
        assert_eq!(
            (exec.kind, spec.kind, proof.kind),
            ("exec", "spec", "proof")
        );
        assert_eq!(
            rust[exec.start..].lines().next().unwrap(),
            "pub fn decide(&self, x: &ExactRat) -> (result: bool)"
        );
        assert_eq!(
            &rust[exec.start..exec.sig_end],
            "pub fn decide(&self, x: &ExactRat) -> (result: bool)"
        );
        assert_eq!(
            &rust[exec.body..exec.end],
            "{\n            let text = \"}内层\";\n            true /* { */\n        }",
        );
        assert_eq!(exec.line, 9);
        assert_eq!(&rust[spec.sig_end..spec.body], " ");
        assert_eq!(&rust[proof.body..proof.end], "{ }");
        assert!(bodyless.bodyless && bodyless.uninterp);
        assert!(!bodyless.external);
        assert_eq!(bodyless.sig_end, bodyless.body);
        assert_eq!(&rust[bodyless.body..bodyless.end], ";");
    }

    #[test]
    fn keeps_ambiguous_names_and_tracks_nested_modules_and_configuration() {
        let rust = r#"
#[cfg(test)]
mod tests {
    pub fn hidden_by_module() {}
}
mod nested {
    #[cfg(all(feature = "feature_a", test))]
    pub fn hidden_by_attribute() {}
    #[cfg_attr(not(test), verifier::external)]
    impl Boxed {
        #[cfg(not(test))]
        pub(crate) fn same() {}
        #[cfg(feature = "other")]
        pub fn same() {}
        fn private() {}
    }
    #[cfg_attr(test, verifier::external_body)]
    pub fn independent() {}
    #[cfg(any(test, feature = "provided"))]
    pub fn maybe_present() {}
}
macro_rules! unsupported {
    () => { pub fn from_macro() {} }
}
"#;
        let entries = index_file(rust, "fixture").unwrap();
        assert_eq!(
            entries.iter().map(|d| d.name.as_str()).collect::<Vec<_>>(),
            ["same", "same", "independent", "maybe_present"]
        );
        let first = &entries[0];
        let second = &entries[1];
        assert!(first.external && second.external);
        assert_eq!(first.module, "fixture");
        assert_eq!(first.module_path, ["nested"]);
        assert_eq!(first.owner, "Boxed");
        assert_eq!(second.owner, first.owner);
        assert!(first.restricted && !second.restricted);
        assert!(!entries[2].external);
        assert!(!entries[3].external);
    }

    #[test]
    fn tracks_bom_shebang_crlf_qualified_macro_and_where_clause() {
        let source = "\u{feff}#!/usr/bin/env run-ferris-编程\r\n\
            verus_builtin_macros::verus! {\r\n\
            pub proof fn g<A>(x: Seq<A>) where A: Copy\r\n\
            ensures x.len() >= 0,\r\n\
            {}\r\n\
            }\r\n";
        let entries = index_file(source, "script").unwrap();
        let entry = &entries[0];
        assert_eq!(entries.len(), 1);
        assert_eq!(entry.line, 3);
        assert!(entry.verus);
        assert_eq!(
            &source[entry.start..entry.sig_end],
            "pub proof fn g<A>(x: Seq<A>) where A: Copy"
        );
        assert_eq!(&source[entry.body..entry.end], "{}");
    }

    #[test]
    fn signature_tokens_preserve_semantics_and_ignore_trivia() {
        let cases = [
            (
                "pub fn f<'a, A /* café */>(&self, x: &'a A) -> (r: bool)",
                "pub fn f<'a, A>(&self, x: &'a A) -> (r: bool)",
            ),
            (
                "pub fn f<'a, A>(&self, x: &'a mut A) -> (r: bool)",
                "pub fn f<'a, A>(&self, x: &'a A) -> (r: bool)",
            ),
            (
                "pub open spec fn f<A>(&self, x: A) -> bool",
                "pub closed spec fn f<A>(&self, x: A) -> bool",
            ),
            (
                "pub fn f<A: Debug>(&self, x: A) -> bool",
                "pub fn f<A: Copy>(&self, x: A) -> bool",
            ),
            (
                "pub fn f<A>(&self, x: A) -> bool",
                "pub(crate) fn f<A>(&self, x: A) -> bool",
            ),
        ];
        for (i, (lhs, rhs)) in cases.into_iter().enumerate() {
            let lhs = format!("verus! {{ impl Item {{ {lhs} ensures true, {{ true }} }} }}");
            let rhs = format!("verus! {{ impl Item {{ {rhs} ensures false, {{ false }} }} }}");
            let lhs = index_file(&lhs, "fixture").unwrap();
            let rhs = index_file(&rhs, "fixture").unwrap();
            assert_eq!(lhs[0].sig_tokens == rhs[0].sig_tokens, i == 0);
        }
    }

    #[test]
    fn rejects_parse_error_inside_verus() {
        let malformed = "pub fn outside() {}\nverus! { pub spec fn broken() -> bool { let = ; } }";
        assert!(index_file(malformed, "broken").is_err());
    }
}

//! Iterative, recursion-free, pure Safe Rust RFC 8259 JSON parser and AST.
//!
//! Designed for arbitrary nesting depths (e.g. `32,768+` frames on a `2 MiB` thread stack)
//! with iterative `Drop`, `Clone`, `PartialEq`, `Eq`, and `core::fmt::Debug` implementations
//! under `#![forbid(unsafe_code)]`.

use core::fmt;

/// Error returned when parsing JSON fails RFC 8259 syntax or UTF-8/surrogate rules.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IterJsonError {
    offset: usize,
    message: &'static str,
}

impl IterJsonError {
    fn new(offset: usize, message: &'static str) -> Self {
        Self { offset, message }
    }

    pub fn offset(&self) -> usize {
        self.offset
    }

    pub fn message(&self) -> &'static str {
        self.message
    }
}

impl fmt::Display for IterJsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "JSON parse error at byte {}: {}", self.offset, self.message)
    }
}

impl std::error::Error for IterJsonError {}

/// Iterative JSON value representation with arbitrary nesting depth support.
pub enum IterJsonValue {
    Null,
    Bool(bool),
    Number(String),
    Str(String),
    Array(Vec<IterJsonValue>),
    Object(Vec<(String, IterJsonValue)>),
}

impl Drop for IterJsonValue {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(v: &IterJsonValue) -> bool {
            matches!(
                v,
                IterJsonValue::Null
                    | IterJsonValue::Bool(_)
                    | IterJsonValue::Number(_)
                    | IterJsonValue::Str(_)
            )
        }
        #[inline]
        fn drain(v: &mut IterJsonValue, stack: &mut Vec<IterJsonValue>) {
            match v {
                IterJsonValue::Null
                | IterJsonValue::Bool(_)
                | IterJsonValue::Number(_)
                | IterJsonValue::Str(_) => {}
                IterJsonValue::Array(items) => {
                    for item in core::mem::take(items) {
                        if !is_leaf(&item) {
                            stack.push(item);
                        }
                    }
                }
                IterJsonValue::Object(entries) => {
                    for (_, val) in core::mem::take(entries) {
                        if !is_leaf(&val) {
                            stack.push(val);
                        }
                    }
                }
            }
        }
        if is_leaf(self) {
            return;
        }
        let mut stack = Vec::new();
        drain(self, &mut stack);
        while let Some(mut next) = stack.pop() {
            drain(&mut next, &mut stack);
        }
    }
}

impl Clone for IterJsonValue {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a IterJsonValue),
            ExitArray(usize),
            ExitObject(Vec<String>),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<IterJsonValue> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IterJsonValue::Null => vals.push(IterJsonValue::Null),
                    IterJsonValue::Bool(b) => vals.push(IterJsonValue::Bool(*b)),
                    IterJsonValue::Number(s) => vals.push(IterJsonValue::Number(s.clone())),
                    IterJsonValue::Str(s) => vals.push(IterJsonValue::Str(s.clone())),
                    IterJsonValue::Array(items) => {
                        ops.push(Op::ExitArray(items.len()));
                        for item in items.iter().rev() {
                            ops.push(Op::Enter(item));
                        }
                    }
                    IterJsonValue::Object(entries) => {
                        let keys: Vec<String> = entries.iter().map(|(k, _)| k.clone()).collect();
                        ops.push(Op::ExitObject(keys));
                        for (_, val) in entries.iter().rev() {
                            ops.push(Op::Enter(val));
                        }
                    }
                },
                Op::ExitArray(len) => {
                    let start = vals.len() - len;
                    let items: Vec<IterJsonValue> = vals.drain(start..).collect();
                    vals.push(IterJsonValue::Array(items));
                }
                Op::ExitObject(keys) => {
                    let start = vals.len() - keys.len();
                    let items: Vec<IterJsonValue> = vals.drain(start..).collect();
                    let entries: Vec<(String, IterJsonValue)> =
                        keys.into_iter().zip(items).collect();
                    vals.push(IterJsonValue::Object(entries));
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl PartialEq for IterJsonValue {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (IterJsonValue::Null, IterJsonValue::Null) => {}
                (IterJsonValue::Bool(a), IterJsonValue::Bool(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (IterJsonValue::Number(a), IterJsonValue::Number(b))
                | (IterJsonValue::Str(a), IterJsonValue::Str(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (IterJsonValue::Array(a), IterJsonValue::Array(b)) => {
                    if a.len() != b.len() {
                        return false;
                    }
                    for (x, y) in a.iter().zip(b.iter()).rev() {
                        stack.push((x, y));
                    }
                }
                (IterJsonValue::Object(a), IterJsonValue::Object(b)) => {
                    if a.len() != b.len() {
                        return false;
                    }
                    for ((ka, va), (kb, vb)) in a.iter().zip(b.iter()).rev() {
                        if ka != kb {
                            return false;
                        }
                        stack.push((va, vb));
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for IterJsonValue {}

impl fmt::Debug for IterJsonValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        enum Tok<'a> {
            Enter(&'a IterJsonValue),
            Str(&'static str),
            DebugStr(&'a str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::DebugStr(s) => write!(f, "{s:?}")?,
                Tok::Enter(node) => match node {
                    IterJsonValue::Null => f.write_str("Null")?,
                    IterJsonValue::Bool(b) => write!(f, "Bool({b:?})")?,
                    IterJsonValue::Number(s) => write!(f, "Number({s:?})")?,
                    IterJsonValue::Str(s) => write!(f, "Str({s:?})")?,
                    IterJsonValue::Array(items) => {
                        f.write_str("Array([")?;
                        stack.push(Tok::Str("])"));
                        for (idx, item) in items.iter().enumerate().rev() {
                            stack.push(Tok::Enter(item));
                            if idx > 0 {
                                stack.push(Tok::Str(", "));
                            }
                        }
                    }
                    IterJsonValue::Object(entries) => {
                        f.write_str("Object([")?;
                        stack.push(Tok::Str("])"));
                        for (idx, (k, v)) in entries.iter().enumerate().rev() {
                            stack.push(Tok::Str(")"));
                            stack.push(Tok::Enter(v));
                            stack.push(Tok::Str(", "));
                            stack.push(Tok::DebugStr(k.as_str()));
                            stack.push(Tok::Str("("));
                            if idx > 0 {
                                stack.push(Tok::Str(", "));
                            }
                        }
                    }
                },
            }
        }
        Ok(())
    }
}

impl IterJsonValue {
    /// Parse an RFC 8259 JSON document iteratively with no recursion depth limit.
    pub fn parse(input: &str) -> Result<Self, IterJsonError> {
        parse_json_iter(input)
    }

    pub fn is_null(&self) -> bool {
        matches!(self, IterJsonValue::Null)
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            IterJsonValue::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            IterJsonValue::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    /// Borrow the raw numeric lexeme iff `self` is `IterJsonValue::Number(s)` and `s` satisfies
    /// strict RFC 8259 JSON number grammar (`is_valid_json_number`).
    pub fn as_number_str(&self) -> Option<&str> {
        match self {
            IterJsonValue::Number(s) if is_valid_json_number(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        self.as_number_str()?.parse::<i64>().ok()
    }

    pub fn as_u64(&self) -> Option<u64> {
        self.as_number_str()?.parse::<u64>().ok()
    }

    pub fn as_i128(&self) -> Option<i128> {
        self.as_number_str()?.parse::<i128>().ok()
    }

    pub fn as_f64(&self) -> Option<f64> {
        let v = self.as_number_str()?.parse::<f64>().ok()?;
        v.is_finite().then_some(v)
    }

    pub fn as_array(&self) -> Option<&[IterJsonValue]> {
        match self {
            IterJsonValue::Array(items) => Some(items.as_slice()),
            _ => None,
        }
    }

    pub fn as_object(&self) -> Option<&[(String, IterJsonValue)]> {
        match self {
            IterJsonValue::Object(entries) => Some(entries.as_slice()),
            _ => None,
        }
    }

    /// Borrow key/value entries iff `self` is a JSON object with pairwise distinct keys.
    pub fn as_unique_object(&self, ctx: &str) -> Result<&[(String, IterJsonValue)], String> {
        let entries = self
            .as_object()
            .ok_or_else(|| format!("{ctx}: expected JSON object"))?;
        let mut seen = std::collections::HashSet::with_capacity(entries.len());
        for (k, _) in entries {
            if !seen.insert(k.as_str()) {
                return Err(format_duplicate_field_error(ctx, k));
            }
        }
        Ok(entries)
    }

    /// Recursively (via explicit heap stack) verify that every JSON object anywhere in `self`
    /// has pairwise distinct keys, including inside arrays and unknown/nested fields.
    pub fn validate_all_unique_keys(&self, ctx: &str) -> Result<(), String> {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                IterJsonValue::Array(items) => {
                    for item in items.iter().rev() {
                        stack.push(item);
                    }
                }
                IterJsonValue::Object(entries) => {
                    let mut seen = std::collections::HashSet::with_capacity(entries.len());
                    for (k, _) in entries {
                        if !seen.insert(k.as_str()) {
                            return Err(format_duplicate_field_error(ctx, k));
                        }
                    }
                    for (_, val) in entries.iter().rev() {
                        stack.push(val);
                    }
                }
                IterJsonValue::Number(raw) => {
                    if !is_valid_json_number(raw) {
                        return Err(format_invalid_json_number_error(raw));
                    }
                }
                IterJsonValue::Null | IterJsonValue::Bool(_) | IterJsonValue::Str(_) => {}
            }
        }
        Ok(())
    }

    /// Parse an RFC 8259 JSON document iteratively and reject duplicate keys at any depth.
    pub fn parse_unique(input: &str, ctx: &str) -> Result<Self, String> {
        let val = Self::parse(input).map_err(|e| format!("{ctx}: {e}"))?;
        val.validate_all_unique_keys(ctx)?;
        Ok(val)
    }

    /// Iteratively serialize `self` as compact RFC 8259 JSON into `w` with no recursion limit.
    pub fn write_json(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        fn write_escaped_str(w: &mut impl std::io::Write, s: &str) -> std::io::Result<()> {
            w.write_all(b"\"")?;
            let bytes = s.as_bytes();
            let mut chunk_start = 0;
            let mut i = 0;
            while i < bytes.len() {
                let b = bytes[i];
                if b == b'"' || b == b'\\' || b < 0x20 {
                    if chunk_start < i {
                        w.write_all(&bytes[chunk_start..i])?;
                    }
                    match b {
                        b'"' => w.write_all(b"\\\"")?,
                        b'\\' => w.write_all(b"\\\\")?,
                        0x08 => w.write_all(b"\\b")?,
                        0x0c => w.write_all(b"\\f")?,
                        b'\n' => w.write_all(b"\\n")?,
                        b'\r' => w.write_all(b"\\r")?,
                        b'\t' => w.write_all(b"\\t")?,
                        other => write!(w, "\\u{:04x}", other)?,
                    }
                    chunk_start = i + 1;
                }
                i += 1;
            }
            if chunk_start < bytes.len() {
                w.write_all(&bytes[chunk_start..])?;
            }
            w.write_all(b"\"")
        }

        enum Tok<'a> {
            Enter(&'a IterJsonValue),
            Bytes(&'static [u8]),
            Str(&'a str),
        }

        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Bytes(bs) => w.write_all(bs)?,
                Tok::Str(s) => write_escaped_str(w, s)?,
                Tok::Enter(node) => match node {
                    IterJsonValue::Null => w.write_all(b"null")?,
                    IterJsonValue::Bool(true) => w.write_all(b"true")?,
                    IterJsonValue::Bool(false) => w.write_all(b"false")?,
                    IterJsonValue::Number(s) => {
                        if !is_valid_json_number(s) {
                            return Err(std::io::Error::new(
                                std::io::ErrorKind::InvalidInput,
                                format_invalid_json_number_error(s),
                            ));
                        }
                        w.write_all(s.as_bytes())?;
                    }
                    IterJsonValue::Str(s) => write_escaped_str(w, s)?,
                    IterJsonValue::Array(items) => {
                        if items.is_empty() {
                            w.write_all(b"[]")?;
                        } else {
                            w.write_all(b"[")?;
                            stack.push(Tok::Bytes(b"]"));
                            for (idx, item) in items.iter().enumerate().rev() {
                                stack.push(Tok::Enter(item));
                                if idx > 0 {
                                    stack.push(Tok::Bytes(b","));
                                }
                            }
                        }
                    }
                    IterJsonValue::Object(entries) => {
                        if entries.is_empty() {
                            w.write_all(b"{}")?;
                        } else {
                            w.write_all(b"{")?;
                            stack.push(Tok::Bytes(b"}"));
                            for (idx, (k, v)) in entries.iter().enumerate().rev() {
                                stack.push(Tok::Enter(v));
                                stack.push(Tok::Bytes(b":"));
                                stack.push(Tok::Str(k.as_str()));
                                if idx > 0 {
                                    stack.push(Tok::Bytes(b","));
                                }
                            }
                        }
                    }
                },
            }
        }
        Ok(())
    }

    /// Iteratively serialize `self` to a compact RFC 8259 JSON `String`, returning an error
    /// if writing fails or any `IterJsonValue::Number` payload violates RFC 8259 syntax.
    pub fn try_to_json_string(&self) -> Result<String, String> {
        let mut buf = Vec::new();
        self.write_json(&mut buf).map_err(|e| e.to_string())?;
        String::from_utf8(buf).map_err(|e| e.to_string())
    }

    /// Iteratively serialize `self` to a compact RFC 8259 JSON `String`, rejecting invalid
    /// `IterJsonValue::Number` payloads without panicking.
    pub fn to_json_string(&self) -> Result<String, String> {
        self.try_to_json_string()
    }

    pub fn get(&self, key: &str) -> Option<&IterJsonValue> {
        self.as_object()?
            .iter()
            .rev()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v)
    }

    pub fn get_index(&self, idx: usize) -> Option<&IterJsonValue> {
        self.as_array()?.get(idx)
    }
}

#[inline]
fn is_json_ws(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r')
}

#[inline]
fn skip_ws(bytes: &[u8], pos: &mut usize) {
    while *pos < bytes.len() && is_json_ws(bytes[*pos]) {
        *pos += 1;
    }
}

fn parse_hex4(bytes: &[u8], pos: &mut usize) -> Result<u16, IterJsonError> {
    if *pos + 4 > bytes.len() {
        return Err(IterJsonError::new(
            *pos,
            "unexpected end of input in \\uXXXX escape",
        ));
    }
    let mut val: u16 = 0;
    for i in 0..4 {
        let b = bytes[*pos + i];
        let d = match b {
            b'0'..=b'9' => (b - b'0') as u16,
            b'a'..=b'f' => (b - b'a' + 10) as u16,
            b'A'..=b'F' => (b - b'A' + 10) as u16,
            _ => {
                return Err(IterJsonError::new(
                    *pos + i,
                    "invalid hex digit in \\uXXXX escape",
                ));
            }
        };
        val = (val << 4) | d;
    }
    *pos += 4;
    Ok(val)
}

fn parse_json_string(input: &str, bytes: &[u8], pos: &mut usize) -> Result<String, IterJsonError> {
    if bytes.get(*pos).copied() != Some(b'"') {
        return Err(IterJsonError::new(*pos, "expected '\"' to start JSON string"));
    }
    *pos += 1;
    let mut out = String::new();
    let mut chunk_start = *pos;
    while *pos < bytes.len() {
        let b = bytes[*pos];
        if b < 0x20 {
            return Err(IterJsonError::new(
                *pos,
                "unescaped control character in JSON string",
            ));
        }
        if b == b'"' {
            out.push_str(&input[chunk_start..*pos]);
            *pos += 1;
            return Ok(out);
        }
        if b == b'\\' {
            out.push_str(&input[chunk_start..*pos]);
            *pos += 1;
            if *pos >= bytes.len() {
                return Err(IterJsonError::new(
                    *pos,
                    "unexpected end of input after '\\' in JSON string",
                ));
            }
            let esc = bytes[*pos];
            *pos += 1;
            match esc {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                b'/' => out.push('/'),
                b'b' => out.push('\x08'),
                b'f' => out.push('\x0c'),
                b'n' => out.push('\n'),
                b'r' => out.push('\r'),
                b't' => out.push('\t'),
                b'u' => {
                    let u1 = parse_hex4(bytes, pos)?;
                    if (0xD800..=0xDBFF).contains(&u1) {
                        if bytes.get(*pos).copied() != Some(b'\\')
                            || bytes.get(*pos + 1).copied() != Some(b'u')
                        {
                            return Err(IterJsonError::new(
                                *pos,
                                "unpaired high UTF-16 surrogate in JSON string",
                            ));
                        }
                        *pos += 2;
                        let u2 = parse_hex4(bytes, pos)?;
                        if !(0xDC00..=0xDFFF).contains(&u2) {
                            return Err(IterJsonError::new(
                                *pos - 4,
                                "invalid low UTF-16 surrogate after high surrogate",
                            ));
                        }
                        let cp = 0x10000 + ((((u1 as u32) - 0xD800) << 10) | ((u2 as u32) - 0xDC00));
                        let ch = char::from_u32(cp).ok_or_else(|| {
                            IterJsonError::new(*pos, "invalid Unicode scalar from surrogate pair")
                        })?;
                        out.push(ch);
                    } else if (0xDC00..=0xDFFF).contains(&u1) {
                        return Err(IterJsonError::new(
                            *pos - 4,
                            "unpaired low UTF-16 surrogate in JSON string",
                        ));
                    } else {
                        let ch = char::from_u32(u1 as u32).ok_or_else(|| {
                            IterJsonError::new(*pos, "invalid Unicode scalar value")
                        })?;
                        out.push(ch);
                    }
                }
                _ => {
                    return Err(IterJsonError::new(
                        *pos - 1,
                        "invalid escape sequence in JSON string",
                    ));
                }
            }
            chunk_start = *pos;
            continue;
        }
        *pos += 1;
    }
    Err(IterJsonError::new(*pos, "unterminated JSON string literal"))
}

fn bounded_utf8_preview(s: &str) -> (String, &'static str) {
    let mut end = 0usize;
    for (count, (idx, ch)) in s.char_indices().enumerate() {
        let next_end = idx + ch.len_utf8();
        if count >= 64 || next_end > 96 {
            break;
        }
        end = next_end;
    }
    let mut preview = String::with_capacity(end.min(96));
    for ch in s[..end].chars() {
        if ch.is_control() {
            preview.push('?');
        } else {
            preview.push(ch);
        }
    }
    let suffix = if end < s.len() { "..." } else { "" };
    (preview, suffix)
}

fn format_duplicate_field_error(ctx: &str, k: &str) -> String {
    let (preview, suffix) = bounded_utf8_preview(k);
    format!(
        "{ctx}: duplicate field `{preview}{suffix}` (len={} bytes)",
        k.len()
    )
}

fn format_invalid_json_number_error(s: &str) -> String {
    let (preview, suffix) = bounded_utf8_preview(s);
    let msg = format!(
        "invalid RFC 8259 JSON number \"{preview}{suffix}\" (len={} bytes)",
        s.len()
    );
    debug_assert!(msg.len() <= 256);
    msg
}

fn scan_json_number(bytes: &[u8], pos: &mut usize) -> Result<(), IterJsonError> {
    if bytes.get(*pos).copied() == Some(b'-') {
        *pos += 1;
    }
    match bytes.get(*pos).copied() {
        Some(b'0') => {
            *pos += 1;
            if matches!(bytes.get(*pos).copied(), Some(b'0'..=b'9')) {
                return Err(IterJsonError::new(*pos, "leading zero not permitted in JSON number"));
            }
        }
        Some(b'1'..=b'9') => {
            *pos += 1;
            while matches!(bytes.get(*pos).copied(), Some(b'0'..=b'9')) {
                *pos += 1;
            }
        }
        _ => {
            return Err(IterJsonError::new(*pos, "expected digit in JSON number"));
        }
    }
    if bytes.get(*pos).copied() == Some(b'.') {
        *pos += 1;
        if !matches!(bytes.get(*pos).copied(), Some(b'0'..=b'9')) {
            return Err(IterJsonError::new(
                *pos,
                "expected digit after '.' in JSON number",
            ));
        }
        while matches!(bytes.get(*pos).copied(), Some(b'0'..=b'9')) {
            *pos += 1;
        }
    }
    if matches!(bytes.get(*pos).copied(), Some(b'e' | b'E')) {
        *pos += 1;
        if matches!(bytes.get(*pos).copied(), Some(b'+' | b'-')) {
            *pos += 1;
        }
        if !matches!(bytes.get(*pos).copied(), Some(b'0'..=b'9')) {
            return Err(IterJsonError::new(
                *pos,
                "expected digit in JSON number exponent",
            ));
        }
        while matches!(bytes.get(*pos).copied(), Some(b'0'..=b'9')) {
            *pos += 1;
        }
    }
    Ok(())
}

/// Returns `true` iff `s` strictly matches the complete RFC 8259 JSON number grammar
/// `-?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?` with no leading/trailing bytes.
pub fn is_valid_json_number(s: &str) -> bool {
    if s.is_empty() {
        return false;
    }
    let bytes = s.as_bytes();
    let mut pos = 0usize;
    scan_json_number(bytes, &mut pos).is_ok() && pos == bytes.len()
}

fn parse_json_number(input: &str, bytes: &[u8], pos: &mut usize) -> Result<String, IterJsonError> {
    let start = *pos;
    scan_json_number(bytes, pos)?;
    Ok(input[start..*pos].to_string())
}

fn parse_json_iter(input: &str) -> Result<IterJsonValue, IterJsonError> {
    enum Container {
        Array(Vec<IterJsonValue>),
        Object {
            entries: Vec<(String, IterJsonValue)>,
            pending_key: Option<String>,
        },
    }
    enum State {
        Value,
        AfterArrayValueOrEnd,
        AfterArrayCommaOrEnd,
        AfterObjectKeyOrEnd,
        AfterObjectColon,
        AfterObjectCommaOrEnd,
        Done(IterJsonValue),
    }

    fn attach_value(
        val: IterJsonValue,
        containers: &mut Vec<Container>,
        state: &mut State,
    ) {
        match containers.last_mut() {
            None => *state = State::Done(val),
            Some(Container::Array(items)) => {
                items.push(val);
                *state = State::AfterArrayCommaOrEnd;
            }
            Some(Container::Object {
                entries,
                pending_key,
            }) => {
                let key = pending_key.take().expect("object key set before value");
                entries.push((key, val));
                *state = State::AfterObjectCommaOrEnd;
            }
        }
    }

    let bytes = input.as_bytes();
    let mut pos: usize = 0;
    let mut containers: Vec<Container> = Vec::new();
    let mut state = State::Value;

    loop {
        match state {
            State::Done(val) => {
                skip_ws(bytes, &mut pos);
                if pos != bytes.len() {
                    return Err(IterJsonError::new(pos, "unexpected trailing characters after JSON value"));
                }
                return Ok(val);
            }
            State::Value => {
                skip_ws(bytes, &mut pos);
                if pos >= bytes.len() {
                    return Err(IterJsonError::new(pos, "unexpected end of JSON input"));
                }
                match bytes[pos] {
                    b'[' => {
                        pos += 1;
                        containers.push(Container::Array(Vec::new()));
                        state = State::AfterArrayValueOrEnd;
                    }
                    b'{' => {
                        pos += 1;
                        containers.push(Container::Object {
                            entries: Vec::new(),
                            pending_key: None,
                        });
                        state = State::AfterObjectKeyOrEnd;
                    }
                    b'"' => {
                        let s = parse_json_string(input, bytes, &mut pos)?;
                        attach_value(IterJsonValue::Str(s), &mut containers, &mut state);
                    }
                    b't' => {
                        if bytes.get(pos..pos + 4) == Some(b"true") {
                            pos += 4;
                            attach_value(IterJsonValue::Bool(true), &mut containers, &mut state);
                        } else {
                            return Err(IterJsonError::new(pos, "invalid token (expected 'true')"));
                        }
                    }
                    b'f' => {
                        if bytes.get(pos..pos + 5) == Some(b"false") {
                            pos += 5;
                            attach_value(IterJsonValue::Bool(false), &mut containers, &mut state);
                        } else {
                            return Err(IterJsonError::new(pos, "invalid token (expected 'false')"));
                        }
                    }
                    b'n' => {
                        if bytes.get(pos..pos + 4) == Some(b"null") {
                            pos += 4;
                            attach_value(IterJsonValue::Null, &mut containers, &mut state);
                        } else {
                            return Err(IterJsonError::new(pos, "invalid token (expected 'null')"));
                        }
                    }
                    b'-' | b'0'..=b'9' => {
                        let num = parse_json_number(input, bytes, &mut pos)?;
                        attach_value(IterJsonValue::Number(num), &mut containers, &mut state);
                    }
                    _ => {
                        return Err(IterJsonError::new(pos, "unexpected byte while expecting JSON value"));
                    }
                }
            }
            State::AfterArrayValueOrEnd => {
                skip_ws(bytes, &mut pos);
                if pos >= bytes.len() {
                    return Err(IterJsonError::new(pos, "unterminated JSON array"));
                }
                if bytes[pos] == b']' {
                    pos += 1;
                    let Some(Container::Array(items)) = containers.pop() else {
                        unreachable!();
                    };
                    attach_value(IterJsonValue::Array(items), &mut containers, &mut state);
                } else {
                    state = State::Value;
                }
            }
            State::AfterArrayCommaOrEnd => {
                skip_ws(bytes, &mut pos);
                if pos >= bytes.len() {
                    return Err(IterJsonError::new(pos, "unterminated JSON array"));
                }
                match bytes[pos] {
                    b',' => {
                        pos += 1;
                        state = State::Value;
                    }
                    b']' => {
                        pos += 1;
                        let Some(Container::Array(items)) = containers.pop() else {
                            unreachable!();
                        };
                        attach_value(IterJsonValue::Array(items), &mut containers, &mut state);
                    }
                    _ => {
                        return Err(IterJsonError::new(pos, "expected ',' or ']' in JSON array"));
                    }
                }
            }
            State::AfterObjectKeyOrEnd => {
                skip_ws(bytes, &mut pos);
                if pos >= bytes.len() {
                    return Err(IterJsonError::new(pos, "unterminated JSON object"));
                }
                if bytes[pos] == b'}' {
                    pos += 1;
                    let Some(Container::Object { entries, .. }) = containers.pop() else {
                        unreachable!();
                    };
                    attach_value(IterJsonValue::Object(entries), &mut containers, &mut state);
                } else {
                    let key = parse_json_string(input, bytes, &mut pos)?;
                    if let Some(Container::Object { pending_key, .. }) = containers.last_mut() {
                        *pending_key = Some(key);
                    }
                    state = State::AfterObjectColon;
                }
            }
            State::AfterObjectColon => {
                skip_ws(bytes, &mut pos);
                if bytes.get(pos).copied() != Some(b':') {
                    return Err(IterJsonError::new(pos, "expected ':' after JSON object key"));
                }
                pos += 1;
                state = State::Value;
            }
            State::AfterObjectCommaOrEnd => {
                skip_ws(bytes, &mut pos);
                if pos >= bytes.len() {
                    return Err(IterJsonError::new(pos, "unterminated JSON object"));
                }
                match bytes[pos] {
                    b',' => {
                        pos += 1;
                        skip_ws(bytes, &mut pos);
                        let key = parse_json_string(input, bytes, &mut pos)?;
                        if let Some(Container::Object { pending_key, .. }) = containers.last_mut() {
                            *pending_key = Some(key);
                        }
                        state = State::AfterObjectColon;
                    }
                    b'}' => {
                        pos += 1;
                        let Some(Container::Object { entries, .. }) = containers.pop() else {
                            unreachable!();
                        };
                        attach_value(IterJsonValue::Object(entries), &mut containers, &mut state);
                    }
                    _ => {
                        return Err(IterJsonError::new(pos, "expected ',' or '}' in JSON object"));
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rfc8259_parsing_escapes_surrogates_numbers_and_errors() {
        let doc = r#" {
            "empty_arr": [],
            "empty_obj": {},
            "bools": [true, false, null],
            "nums": [0, -42, 3.125, -1.5e2, 9223372036854775807, -170141183460469231731687303715884105728],
            "text": "a\"b\\c\/d\b\f\n\r\t\u0041\uD83D\uDE80"
        } "#;
        let v = IterJsonValue::parse(doc).expect("valid RFC 8259 JSON");
        assert_eq!(v.get("empty_arr").unwrap().as_array(), Some(&[][..]));
        assert_eq!(v.get("empty_obj").unwrap().as_object(), Some(&[][..]));
        let bools = v.get("bools").unwrap();
        assert_eq!(bools.get_index(0).unwrap().as_bool(), Some(true));
        assert_eq!(bools.get_index(1).unwrap().as_bool(), Some(false));
        assert!(bools.get_index(2).unwrap().is_null());

        let nums = v.get("nums").unwrap();
        assert_eq!(nums.get_index(0).unwrap().as_i64(), Some(0));
        assert_eq!(nums.get_index(1).unwrap().as_i64(), Some(-42));
        assert_eq!(nums.get_index(2).unwrap().as_f64(), Some(3.125));
        assert_eq!(nums.get_index(3).unwrap().as_f64(), Some(-150.0));
        assert_eq!(nums.get_index(4).unwrap().as_u64(), Some(i64::MAX as u64));
        assert_eq!(nums.get_index(5).unwrap().as_i128(), Some(i128::MIN));

        assert_eq!(
            v.get("text").unwrap().as_str(),
            Some("a\"b\\c/d\x08\x0c\n\r\tA🚀")
        );

        let shallow_arr = IterJsonValue::Array(vec![
            IterJsonValue::Null,
            IterJsonValue::Bool(true),
            IterJsonValue::Number("12".to_string()),
        ]);
        assert_eq!(
            format!("{shallow_arr:?}"),
            "Array([Null, Bool(true), Number(\"12\")])"
        );
        let shallow_obj = IterJsonValue::Object(vec![
            ("k".to_string(), IterJsonValue::Str("v".to_string())),
            ("a".to_string(), shallow_arr.clone()),
        ]);
        assert_eq!(
            format!("{shallow_obj:?}"),
            "Object([(\"k\", Str(\"v\")), (\"a\", Array([Null, Bool(true), Number(\"12\")]))])"
        );
        assert_eq!(shallow_obj, shallow_obj.clone());

        // Strict RFC 8259 rejections
        for bad in [
            "",
            "   ",
            "null garbage",
            "01",
            "-01",
            "+1",
            "1.",
            "1e",
            "1e+",
            "[1,]",
            "{\"a\":1,}",
            "{\"a\":1 \"b\":2}",
            "\"\n\"",
            "\"\\x41\"",
            "\"\\uD83D\"",
            "\"\\uDC00\"",
            "\"\\uD83D\\u0041\"",
            "{1:2}",
            "[1, 2",
        ] {
            assert!(
                IterJsonValue::parse(bad).is_err(),
                "expected parse error for {bad:?}"
            );
        }
    }

    #[test]
    fn deep_32768_json_parse_clone_eq_debug_drop_on_2mib_stack() {
        let handle = std::thread::Builder::new()
            .name("iter_json_32768".to_string())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                const DEPTH: usize = 32_768;

                let mut arr_src = String::with_capacity(DEPTH * 2 + 16);
                for _ in 0..DEPTH {
                    arr_src.push('[');
                }
                arr_src.push_str(r#""\uD83D\uDE80""#);
                for _ in 0..DEPTH {
                    arr_src.push(']');
                }
                let arr_val = IterJsonValue::parse(&arr_src).expect("parse 32768-deep JSON array");
                let arr_cloned = arr_val.clone();
                assert_eq!(arr_val, arr_cloned);
                let arr_dbg = format!("{arr_cloned:?}");
                assert!(arr_dbg.starts_with("Array([Array(["));
                assert!(arr_dbg.contains("Str(\"🚀\")"));
                drop(arr_dbg);
                drop(arr_cloned);
                drop(arr_val);

                let mut obj_src = String::with_capacity(DEPTH * 7 + 16);
                for _ in 0..DEPTH {
                    obj_src.push_str(r#"{"n":"#);
                }
                obj_src.push_str("true");
                for _ in 0..DEPTH {
                    obj_src.push('}');
                }
                let obj_val = IterJsonValue::parse(&obj_src).expect("parse 32768-deep JSON object");
                let obj_cloned = obj_val.clone();
                assert_eq!(obj_val, obj_cloned);
                let obj_dbg = format!("{obj_cloned:?}");
                assert!(obj_dbg.starts_with("Object([(\"n\", Object(["));
                assert!(obj_dbg.contains("Bool(true)"));
                drop(obj_dbg);
                drop(obj_cloned);
                drop(obj_val);
            })
            .expect("spawn iter_json_32768 thread");
        handle.join().expect("iter_json_32768 thread panicked");
    }

    #[test]
    fn duplicate_object_keys_rejected_by_as_unique_object() {
        let dup = IterJsonValue::parse(r#"{"a": 1, "b": 2, "a": 3}"#).expect("valid RFC 8259 JSON");
        assert_eq!(dup.get("a").and_then(IterJsonValue::as_i64), Some(3));
        let err = dup
            .as_unique_object("policy root")
            .expect_err("duplicate key must be rejected");
        assert!(err.contains("duplicate field"), "unexpected err: {err}");
        assert!(err.contains("`a`"), "unexpected err: {err}");

        let ok = IterJsonValue::parse(r#"{"a": 1, "b": 2}"#).unwrap();
        let entries = ok.as_unique_object("policy root").expect("unique keys");
        assert_eq!(entries.len(), 2);

        let arr = IterJsonValue::parse("[1, 2]").unwrap();
        assert!(arr.as_unique_object("policy root").is_err());

        // Deep/nested duplicate keys inside unknown fields and inside arrays.
        let nested_dup = r#"{"ok":1,"metadata":{"a":1,"x":2,"x":3}}"#;
        let nested_err = IterJsonValue::parse_unique(nested_dup, "policy")
            .expect_err("nested duplicate key must be rejected");
        assert!(nested_err.contains("duplicate field `x`"), "unexpected err: {nested_err}");

        let arr_dup = r#"{"items":[{"k":1},{"inner":[true,{"z":1,"z":2}]}]}"#;
        let arr_err = IterJsonValue::parse_unique(arr_dup, "trace")
            .expect_err("deep array duplicate key must be rejected");
        assert!(arr_err.contains("duplicate field `z`"), "unexpected err: {arr_err}");

        // Control chars, quotes, backslashes, and non-ASCII roundtrip in write_json / to_json_string.
        let ctrl_str: String = (0u8..0x20).map(|b| b as char).collect();
        let complex = IterJsonValue::Object(vec![
            ("empty_arr".to_string(), IterJsonValue::Array(vec![])),
            ("empty_obj".to_string(), IterJsonValue::Object(vec![])),
            ("null".to_string(), IterJsonValue::Null),
            ("bools".to_string(), IterJsonValue::Array(vec![IterJsonValue::Bool(true), IterJsonValue::Bool(false)])),
            ("num".to_string(), IterJsonValue::Number("-1.5e2".to_string())),
            ("str".to_string(), IterJsonValue::Str(format!("a\"b\\c\x00\x01\x08\x0c\n\r\t{ctrl_str}🚀"))),
        ]);
        let json_out = complex.to_json_string().expect("serialize valid JSON");
        assert_eq!(complex.try_to_json_string().as_deref(), Ok(json_out.as_str()));
        assert!(json_out.contains("\\u0000"));
        assert!(json_out.contains("\\u001f"));
        assert!(json_out.contains("\\b\\f\\n\\r\\t"));
        let reparsed = IterJsonValue::parse_unique(&json_out, "roundtrip").expect("reparse written JSON");
        assert_eq!(complex, reparsed);
    }

    #[test]
    fn deep_32768_validate_unique_write_json_roundtrip_on_2mib_stack() {
        let handle = std::thread::Builder::new()
            .name("iter_json_write_32768".to_string())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                const DEPTH: usize = 32_768;

                let mut obj_src = String::with_capacity(DEPTH * 7 + 32);
                for _ in 0..DEPTH {
                    obj_src.push_str(r#"{"n":"#);
                }
                obj_src.push_str(r#"["ok",{"a":1,"b":2}]"#);
                for _ in 0..DEPTH {
                    obj_src.push('}');
                }
                let val = IterJsonValue::parse_unique(&obj_src, "deep")
                    .expect("parse_unique 32768-deep object");
                let mut written = Vec::new();
                val.write_json(&mut written).expect("write_json 32768-deep object");
                let written_str = String::from_utf8(written).expect("valid utf8");
                assert_eq!(written_str, obj_src);
                let roundtrip = IterJsonValue::parse_unique(&written_str, "roundtrip")
                    .expect("roundtrip 32768-deep parse_unique");
                assert_eq!(val, roundtrip);
                drop(roundtrip);
                drop(written_str);
                drop(val);

                // Duplicate at depth 32,768 must still be caught cleanly on 2 MiB stack.
                let mut dup_src = String::with_capacity(DEPTH * 6 + 32);
                for _ in 0..DEPTH {
                    dup_src.push_str(r#"{"d":"#);
                }
                dup_src.push_str(r#"{"x":1,"x":2}"#);
                for _ in 0..DEPTH {
                    dup_src.push('}');
                }
                let err = IterJsonValue::parse_unique(&dup_src, "deep_dup")
                    .expect_err("deep duplicate key at depth 32768 must fail");
                assert!(err.contains("duplicate field `x`"), "unexpected err: {err}");
            })
            .expect("spawn iter_json_write_32768 thread");
        handle.join().expect("iter_json_write_32768 thread panicked");
    }

    #[test]
    fn json_number_validation_rejects_malformed_numbers_with_bounded_error() {
        let corrupted = IterJsonValue::Array(vec![IterJsonValue::Number("0,1".to_string())]);
        let mut sink = Vec::new();
        let write_err = corrupted
            .write_json(&mut sink)
            .expect_err("malformed Number('0,1') must not write '[0,1]'");
        assert_eq!(write_err.kind(), std::io::ErrorKind::InvalidInput);
        assert!(sink.is_empty() || sink == b"[", "unexpected sink bytes: {sink:?}");
        assert!(corrupted.try_to_json_string().is_err());
        assert!(corrupted.to_json_string().is_err());

        for bad in [
            "0,1", "NaN", "Infinity", "+1", "01", "1.", ".5", "", " 1", "1e+",
        ] {
            assert!(
                !is_valid_json_number(bad),
                "expected is_valid_json_number({bad:?}) == false"
            );
            let v = IterJsonValue::Number(bad.to_string());
            let mut out = Vec::new();
            let err = v
                .write_json(&mut out)
                .expect_err("write_json must reject malformed number");
            assert_eq!(err.kind(), std::io::ErrorKind::InvalidInput);
            assert!(out.is_empty());
            assert!(v.try_to_json_string().is_err());
            assert!(v.to_json_string().is_err());
        }

        // Huge 1 MiB malformed number (multi-byte UTF-8 emojis + ASCII) produces <= 256-byte error.
        let mut huge_bad = "🚀".repeat(300_000);
        huge_bad.push_str("bad");
        assert!(!is_valid_json_number(&huge_bad));
        let huge_val = IterJsonValue::Number(huge_bad);
        let mut out = Vec::new();
        let huge_err = huge_val
            .write_json(&mut out)
            .expect_err("1 MiB malformed number must fail cleanly");
        assert_eq!(huge_err.kind(), std::io::ErrorKind::InvalidInput);
        let err_str = huge_err.to_string();
        assert!(
            err_str.len() <= 256,
            "error message too long ({} bytes): {err_str}",
            err_str.len()
        );
        assert!(err_str.contains("len="), "missing total length: {err_str}");

        let huge_str_err = huge_val
            .to_json_string()
            .expect_err("to_json_string must return bounded Err");
        assert!(huge_str_err.len() <= 256);

        // Huge 1 MiB duplicate object key produces <= 256-byte error in both
        // `as_unique_object` and `validate_all_unique_keys` / `parse_unique`.
        let mut huge_key = "🚀".repeat(300_000);
        huge_key.push_str("tail");
        let dup_obj = IterJsonValue::Object(vec![
            (huge_key.clone(), IterJsonValue::Null),
            (huge_key.clone(), IterJsonValue::Bool(true)),
        ]);
        let err_top = dup_obj
            .as_unique_object("policy")
            .expect_err("1 MiB duplicate key must fail in as_unique_object");
        assert!(
            err_top.len() <= 256,
            "duplicate key error too long ({} bytes): {err_top}",
            err_top.len()
        );
        assert!(err_top.contains("duplicate field `"));
        assert!(err_top.contains("bytes)"));

        let nested_dup_obj = IterJsonValue::Array(vec![dup_obj]);
        let err_nested = nested_dup_obj
            .validate_all_unique_keys("trace")
            .expect_err("1 MiB duplicate key must fail in validate_all_unique_keys");
        assert!(
            err_nested.len() <= 256,
            "nested duplicate key error too long ({} bytes): {err_nested}",
            err_nested.len()
        );
        assert!(err_nested.contains("duplicate field `"));
        assert!(err_nested.contains("bytes)"));

        let huge_json = format!("{{\"{k}\":1,\"{k}\":2}}", k = "k".repeat(1_048_576));
        let err_parse_unique = IterJsonValue::parse_unique(&huge_json, "doc")
            .expect_err("1 MiB ASCII duplicate key must fail in parse_unique");
        assert!(
            err_parse_unique.len() <= 256,
            "parse_unique duplicate key error too long ({} bytes): {err_parse_unique}",
            err_parse_unique.len()
        );
        assert!(err_parse_unique.contains("len=1048576 bytes"));

        // Valid RFC 8259 numbers write cleanly and roundtrip through IterJsonValue::parse.
        for good in ["0", "-0", "-123.45e+6", "1e-0"] {
            assert!(
                is_valid_json_number(good),
                "expected is_valid_json_number({good:?}) == true"
            );
            let v = IterJsonValue::Number(good.to_string());
            let encoded = v.to_json_string().expect("valid number encodes");
            assert_eq!(encoded, good);
            assert_eq!(v.try_to_json_string().as_deref(), Ok(good));
            let mut buf = Vec::new();
            v.write_json(&mut buf).expect("write_json valid number");
            assert_eq!(buf, good.as_bytes());
            let reparsed = IterJsonValue::parse(&encoded).expect("roundtrip parse");
            assert_eq!(reparsed, v);
        }
    }

    #[test]
    fn number_accessors_enforce_strict_rfc8259_grammar() {
        for bad in ["01", "+1", "-00", "1.", ".5", "0,1", " 1", ""] {
            let v = IterJsonValue::Number(bad.to_string());
            assert_eq!(v.as_number_str(), None, "bad number_str for {bad:?}");
            assert_eq!(v.as_i64(), None, "bad i64 for {bad:?}");
            assert_eq!(v.as_u64(), None, "bad u64 for {bad:?}");
            assert_eq!(v.as_i128(), None, "bad i128 for {bad:?}");
            assert_eq!(v.as_f64(), None, "bad f64 for {bad:?}");
        }

        let zero = IterJsonValue::Number("0".to_string());
        assert_eq!(zero.as_number_str(), Some("0"));
        assert_eq!(zero.as_i64(), Some(0));
        assert_eq!(zero.as_u64(), Some(0));
        assert_eq!(zero.as_i128(), Some(0));
        assert_eq!(zero.as_f64(), Some(0.0));

        let neg_zero = IterJsonValue::Number("-0".to_string());
        assert_eq!(neg_zero.as_number_str(), Some("-0"));
        assert_eq!(neg_zero.as_i64(), Some(0));
        assert_eq!(neg_zero.as_u64(), None);
        assert_eq!(neg_zero.as_i128(), Some(0));
        assert_eq!(neg_zero.as_f64(), Some(-0.0));

        let one = IterJsonValue::Number("1".to_string());
        assert_eq!(one.as_number_str(), Some("1"));
        assert_eq!(one.as_i64(), Some(1));
        assert_eq!(one.as_u64(), Some(1));
        assert_eq!(one.as_i128(), Some(1));
        assert_eq!(one.as_f64(), Some(1.0));

        let neg42 = IterJsonValue::Number("-42".to_string());
        assert_eq!(neg42.as_number_str(), Some("-42"));
        assert_eq!(neg42.as_i64(), Some(-42));
        assert_eq!(neg42.as_u64(), None);
        assert_eq!(neg42.as_i128(), Some(-42));
        assert_eq!(neg42.as_f64(), Some(-42.0));

        let frac = IterJsonValue::Number("12.34e-5".to_string());
        assert_eq!(frac.as_number_str(), Some("12.34e-5"));
        assert_eq!(frac.as_i64(), None);
        assert_eq!(frac.as_u64(), None);
        assert_eq!(frac.as_i128(), None);
        let fv = frac.as_f64().expect("valid f64 for 12.34e-5");
        assert!((fv - 12.34e-5_f64).abs() < 1e-18);
    }

    #[test]
    fn validate_all_unique_keys_rejects_malformed_numbers_in_deep_metadata() {
        for bad in ["01", "+1", "-00", "0,1", "1.", ".5", "NaN", ""] {
            let doc = IterJsonValue::Object(vec![
                ("ok".to_string(), IterJsonValue::Bool(true)),
                (
                    "metadata".to_string(),
                    IterJsonValue::Array(vec![IterJsonValue::Object(vec![(
                        "nested".to_string(),
                        IterJsonValue::Number(bad.to_string()),
                    )])]),
                ),
            ]);
            let err = doc
                .validate_all_unique_keys("policy")
                .expect_err("deep malformed Number must be rejected by validate_all_unique_keys");
            assert!(
                err.contains("invalid RFC 8259 JSON number"),
                "unexpected err for {bad:?}: {err}"
            );
            assert!(err.len() <= 256, "err len {} > 256", err.len());
        }

        // 1 MiB invalid number buried inside deep unknown metadata array yields bounded Err <= 256 B.
        let mut huge = "🚀".repeat(300_000);
        huge.push_str("bad");
        let deep_huge = IterJsonValue::Object(vec![(
            "metadata".to_string(),
            IterJsonValue::Array(vec![IterJsonValue::Number(huge)]),
        )]);
        let huge_err = deep_huge
            .validate_all_unique_keys("policy")
            .expect_err("1 MiB malformed Number in metadata must fail");
        assert!(
            huge_err.len() <= 256,
            "error too long ({} bytes): {huge_err}",
            huge_err.len()
        );
        assert!(huge_err.contains("len="));
    }
}

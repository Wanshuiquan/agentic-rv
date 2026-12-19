//! Relational schema symbols, canonical identifier allocation, and SQL formatting helpers
//! mirroring `CrvBlock7/Relational.lean`.

use std::collections::BTreeMap;

use crv_core::{CoreFormula, IntFormula};

/// Injective symbol table mapping `(relation_name, arity)` to sequential table IDs `r_<id>_facts`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelSymbolTable {
    entries: Vec<(String, usize)>,
    index: BTreeMap<(String, usize), usize>,
}

impl RelSymbolTable {
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            index: BTreeMap::new(),
        }
    }

    pub fn intern(&mut self, name: &str, arity: usize) -> usize {
        if let Some(&id) = self.index.get(&(name.to_owned(), arity)) {
            return id;
        }
        let id = self.entries.len();
        self.entries.push((name.to_owned(), arity));
        self.index.insert((name.to_owned(), arity), id);
        id
    }

    pub fn id_of(&self, name: &str, arity: usize) -> Option<usize> {
        self.index.get(&(name.to_owned(), arity)).copied()
    }

    pub fn entries(&self) -> &[(String, usize)] {
        &self.entries
    }

    pub fn table_name(id: usize) -> String {
        format!("r_{id}_facts")
    }

    /// Iteratively collect every `(rel, arity)` referenced by a `CoreFormula`.
    pub fn from_core_formula(f: &CoreFormula) -> Self {
        let mut tbl = Self::new();
        tbl.extend_from_core_formula(f);
        tbl
    }

    pub fn extend_from_core_formula(&mut self, f: &CoreFormula) {
        let mut stack = vec![f];
        while let Some(node) = stack.pop() {
            match node {
                CoreFormula::Atom(_) | CoreFormula::Tp(_) => {}
                CoreFormula::Rel { rel, args } => {
                    self.intern(rel, args.len());
                }
                CoreFormula::Neg(p)
                | CoreFormula::Prev(_, p)
                | CoreFormula::Once(_, p)
                | CoreFormula::Next(_, p)
                | CoreFormula::Eventually(_, p)
                | CoreFormula::ExAdom(p)
                | CoreFormula::ExR(p) => stack.push(p),
                CoreFormula::Conj(p, q)
                | CoreFormula::Disj(p, q)
                | CoreFormula::Since(_, p, q)
                | CoreFormula::Until(_, p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
    }

    /// Iteratively collect every `(rel, arity)` referenced by an `IntFormula`.
    pub fn from_int_formula(f: &IntFormula) -> Self {
        let mut tbl = Self::new();
        tbl.extend_from_int_formula(f);
        tbl
    }

    pub fn extend_from_int_formula(&mut self, f: &IntFormula) {
        let mut stack = vec![f];
        while let Some(node) = stack.pop() {
            match node {
                IntFormula::Atom(_) | IntFormula::Tp(_) => {}
                IntFormula::Rel { rel, args } => {
                    self.intern(rel, args.len());
                }
                IntFormula::Neg(p)
                | IntFormula::Prev(_, p)
                | IntFormula::Once(_, p)
                | IntFormula::Next(_, p)
                | IntFormula::Eventually(_, p)
                | IntFormula::ExAdom(p)
                | IntFormula::ExZ(p) => stack.push(p),
                IntFormula::Conj(p, q)
                | IntFormula::Disj(p, q)
                | IntFormula::Since(_, p, q)
                | IntFormula::Until(_, p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
    }
}

impl Default for RelSymbolTable {
    fn default() -> Self {
        Self::new()
    }
}

/// Column list for a context schema at `ExAdom` depth `depth`: `[_seed, c_0, ..., c_{depth-1}]`.
pub fn ctx_col_names(depth: usize) -> Vec<String> {
    let mut cols = Vec::with_capacity(depth + 1);
    cols.push("_seed".to_owned());
    for i in 0..depth {
        cols.push(format!("c_{i}"));
    }
    cols
}

/// Comma-separated column list with optional table alias prefix (e.g. `c._seed, c.c_0`).
pub fn qualified_cols(alias: &str, cols: &[String]) -> String {
    cols.iter()
        .map(|c| format!("{alias}.{c}"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Comma-separated unqualified column list.
pub fn plain_cols(cols: &[String]) -> String {
    cols.join(", ")
}

/// Equality predicate joining two context schemas of the same depth (`a._seed = b._seed AND ...`).
pub fn ctx_eq(lhs_alias: &str, rhs_alias: &str, depth: usize) -> String {
    let cols = ctx_col_names(depth);
    cols.iter()
        .map(|c| format!("{lhs_alias}.{c} = {rhs_alias}.{c}"))
        .collect::<Vec<_>>()
        .join(" AND ")
}

/// Resolve de Bruijn variable `v` at `ExAdom` depth `depth`.
/// If `v < depth`, returns `Ok(col_index)` referring to `c_{col_index}` where `col_index = depth - 1 - v`.
/// Otherwise returns `Err(env_index)` referring to `env[v - depth]`.
pub fn resolve_var(v: usize, depth: usize) -> Result<usize, usize> {
    if v < depth {
        Ok(depth - 1 - v)
    } else {
        Err(v - depth)
    }
}

/// Escape a string for a single-quoted SQL string literal.
pub fn sql_quote_str(s: &str) -> String {
    let escaped = s.replace('\'', "''");
    format!("'{escaped}'")
}

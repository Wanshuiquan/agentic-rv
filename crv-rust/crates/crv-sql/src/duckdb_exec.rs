//! Safe-Rust DuckDB execution engine, `VArrowScalar` exact-arithmetic UDFs, and
//! micro-batch streaming monitors (`DuckDbRealStreamMonitor`, `DuckDbIntStreamMonitor`).

use std::collections::{HashMap, HashSet, VecDeque};
use std::error::Error as StdError;
use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use crv_core::{
    CmpOp, ExactRat, IndexedTrace, IntIndexedTrace, IntSnapshot, Interval, Snapshot,
    trace_times_in_data_domain,
};
use duckdb::arrow::array::{Array, BooleanArray, RecordBatch, StringArray, StringViewArray};
use duckdb::arrow::datatypes::DataType;
use duckdb::params;
use duckdb::types::Value;
use duckdb::vscalar::arrow::{ArrowFunctionSignature, VArrowScalar};
use duckdb::{Connection, ToSql};
use num_bigint::BigInt;
use num_traits::{Signed, Zero};

use crate::arith::{
    IntArithPlan, OptTraceStats, RealArithPlan, canonical_bigrat_str, canonical_int_str,
    canonical_rat_str, compute_clock_window_bounds, exact_rat_is_wf, int_batch_fits_plan,
    parse_canonical_int, parse_canonical_rat, plan_int_arith, plan_real_arith,
    real_batch_fits_plan, scale_rat_exact, try_orig_int_scaled_plan, try_orig_real_scaled_plan,
};
use crate::ra::{RelSymbolTable, sql_quote_str};
use crate::{IntSqlProgram, RealSqlProgram, SqlArithTier, SqlEvalStats, SqlExecError, SqlPlanMode};

static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(0);

fn dberr(e: duckdb::Error) -> SqlExecError {
    SqlExecError::DuckDb(e.to_string())
}

fn is_forbidden_tmp_path(p: &std::path::Path) -> bool {
    p.starts_with("/tmp") || p.starts_with("/var/tmp")
}

fn alloc_duckdb_temp_dir() -> Result<PathBuf, SqlExecError> {
    let base = match std::env::var_os("TMPDIR") {
        Some(dir) if !dir.is_empty() => {
            let pb = PathBuf::from(dir);
            if is_forbidden_tmp_path(&pb) {
                PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                    .join("..")
                    .join("..")
                    .join("..")
                    .join(".tmp")
            } else {
                pb
            }
        }
        _ => PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
            .join("..")
            .join(".tmp"),
    };
    let seq = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
    let dir = base.join(format!("duckdb_tmp_{}_{}", std::process::id(), seq));
    fs::create_dir_all(&dir)
        .map_err(|e| SqlExecError::DuckDb(format!("failed to create temp dir {}: {e}", dir.display())))?;
    Ok(dir)
}

fn get_str_value(col: &Arc<dyn Array>, row: usize) -> Result<Option<String>, Box<dyn StdError>> {
    if col.is_null(row) {
        return Ok(None);
    }
    if let Some(arr) = col.as_any().downcast_ref::<StringArray>() {
        return Ok(Some(arr.value(row).to_owned()));
    }
    if let Some(arr) = col.as_any().downcast_ref::<StringViewArray>() {
        return Ok(Some(arr.value(row).to_owned()));
    }
    Err(format!("unsupported Arrow string column type: {:?}", col.data_type()).into())
}

fn get_bool_value(col: &Arc<dyn Array>, row: usize) -> Result<Option<bool>, Box<dyn StdError>> {
    if col.is_null(row) {
        return Ok(None);
    }
    if let Some(arr) = col.as_any().downcast_ref::<BooleanArray>() {
        return Ok(Some(arr.value(row)));
    }
    Err(format!("unsupported Arrow boolean column type: {:?}", col.data_type()).into())
}

fn parse_cmp_op_str(s: &str) -> Result<CmpOp, Box<dyn StdError>> {
    match s {
        "=" => Ok(CmpOp::Eq),
        "<>" | "!=" => Ok(CmpOp::Ne),
        "<" => Ok(CmpOp::Lt),
        "<=" => Ok(CmpOp::Le),
        ">" => Ok(CmpOp::Gt),
        ">=" => Ok(CmpOp::Ge),
        other => Err(format!("unknown comparison operator '{other}'").into()),
    }
}

struct RatAddScalar;
impl VArrowScalar for RatAddScalar {
    type State = ();
    fn invoke(_: &(), input: RecordBatch) -> Result<Arc<dyn Array>, Box<dyn StdError>> {
        let mut out = Vec::with_capacity(input.num_rows());
        for i in 0..input.num_rows() {
            match (get_str_value(input.column(0), i)?, get_str_value(input.column(1), i)?) {
                (Some(a), Some(b)) => {
                    let ra = parse_canonical_rat(&a)?;
                    let rb = parse_canonical_rat(&b)?;
                    out.push(Some(canonical_bigrat_str(&(ra + rb))));
                }
                _ => out.push(None),
            }
        }
        Ok(Arc::new(StringArray::from(out)))
    }
    fn signatures() -> Vec<ArrowFunctionSignature> {
        vec![ArrowFunctionSignature::exact(
            vec![DataType::Utf8, DataType::Utf8],
            DataType::Utf8,
        )]
    }
}

struct RatSubScalar;
impl VArrowScalar for RatSubScalar {
    type State = ();
    fn invoke(_: &(), input: RecordBatch) -> Result<Arc<dyn Array>, Box<dyn StdError>> {
        let mut out = Vec::with_capacity(input.num_rows());
        for i in 0..input.num_rows() {
            match (get_str_value(input.column(0), i)?, get_str_value(input.column(1), i)?) {
                (Some(a), Some(b)) => {
                    let ra = parse_canonical_rat(&a)?;
                    let rb = parse_canonical_rat(&b)?;
                    out.push(Some(canonical_bigrat_str(&(ra - rb))));
                }
                _ => out.push(None),
            }
        }
        Ok(Arc::new(StringArray::from(out)))
    }
    fn signatures() -> Vec<ArrowFunctionSignature> {
        vec![ArrowFunctionSignature::exact(
            vec![DataType::Utf8, DataType::Utf8],
            DataType::Utf8,
        )]
    }
}

struct RatMulScalar;
impl VArrowScalar for RatMulScalar {
    type State = ();
    fn invoke(_: &(), input: RecordBatch) -> Result<Arc<dyn Array>, Box<dyn StdError>> {
        let mut out = Vec::with_capacity(input.num_rows());
        for i in 0..input.num_rows() {
            match (get_str_value(input.column(0), i)?, get_str_value(input.column(1), i)?) {
                (Some(a), Some(b)) => {
                    let ra = parse_canonical_rat(&a)?;
                    let rb = parse_canonical_rat(&b)?;
                    out.push(Some(canonical_bigrat_str(&(ra * rb))));
                }
                _ => out.push(None),
            }
        }
        Ok(Arc::new(StringArray::from(out)))
    }
    fn signatures() -> Vec<ArrowFunctionSignature> {
        vec![ArrowFunctionSignature::exact(
            vec![DataType::Utf8, DataType::Utf8],
            DataType::Utf8,
        )]
    }
}

struct RatCmpScalar;
impl VArrowScalar for RatCmpScalar {
    type State = ();
    fn invoke(_: &(), input: RecordBatch) -> Result<Arc<dyn Array>, Box<dyn StdError>> {
        let mut out = Vec::with_capacity(input.num_rows());
        for i in 0..input.num_rows() {
            match (
                get_str_value(input.column(0), i)?,
                get_str_value(input.column(1), i)?,
                get_str_value(input.column(2), i)?,
            ) {
                (Some(op_s), Some(a), Some(b)) => {
                    let op = parse_cmp_op_str(&op_s)?;
                    let ra = parse_canonical_rat(&a)?;
                    let rb = parse_canonical_rat(&b)?;
                    out.push(Some(crate::arith::eval_cmp_op(op, &ra, &rb)));
                }
                _ => out.push(None),
            }
        }
        Ok(Arc::new(BooleanArray::from(out)))
    }
    fn signatures() -> Vec<ArrowFunctionSignature> {
        vec![ArrowFunctionSignature::exact(
            vec![DataType::Utf8, DataType::Utf8, DataType::Utf8],
            DataType::Boolean,
        )]
    }
}

struct RatWithinScalar;
impl VArrowScalar for RatWithinScalar {
    type State = ();
    fn invoke(_: &(), input: RecordBatch) -> Result<Arc<dyn Array>, Box<dyn StdError>> {
        let mut out = Vec::with_capacity(input.num_rows());
        for i in 0..input.num_rows() {
            match (
                get_str_value(input.column(0), i)?,
                get_str_value(input.column(1), i)?,
                get_str_value(input.column(2), i)?,
                get_bool_value(input.column(3), i)?,
                get_str_value(input.column(4), i)?,
                get_bool_value(input.column(5), i)?,
            ) {
                (Some(hi_s), Some(lo_s), Some(left_s), Some(left_open), Some(right_s), Some(right_open)) => {
                    let diff = parse_canonical_rat(&hi_s)? - parse_canonical_rat(&lo_s)?;
                    let left = parse_canonical_rat(&left_s)?;
                    let lo_ok = if left_open { diff > left } else { diff >= left };
                    let hi_ok = if right_s.is_empty() {
                        true
                    } else {
                        let right = parse_canonical_rat(&right_s)?;
                        if right_open { diff < right } else { diff <= right }
                    };
                    out.push(Some(lo_ok && hi_ok));
                }
                _ => out.push(None),
            }
        }
        Ok(Arc::new(BooleanArray::from(out)))
    }
    fn signatures() -> Vec<ArrowFunctionSignature> {
        vec![ArrowFunctionSignature::exact(
            vec![
                DataType::Utf8,
                DataType::Utf8,
                DataType::Utf8,
                DataType::Boolean,
                DataType::Utf8,
                DataType::Boolean,
            ],
            DataType::Boolean,
        )]
    }
}

struct IntAddScalar;
impl VArrowScalar for IntAddScalar {
    type State = ();
    fn invoke(_: &(), input: RecordBatch) -> Result<Arc<dyn Array>, Box<dyn StdError>> {
        let mut out = Vec::with_capacity(input.num_rows());
        for i in 0..input.num_rows() {
            match (get_str_value(input.column(0), i)?, get_str_value(input.column(1), i)?) {
                (Some(a), Some(b)) => {
                    let ia = parse_canonical_int(&a)?;
                    let ib = parse_canonical_int(&b)?;
                    out.push(Some((ia + ib).to_string()));
                }
                _ => out.push(None),
            }
        }
        Ok(Arc::new(StringArray::from(out)))
    }
    fn signatures() -> Vec<ArrowFunctionSignature> {
        vec![ArrowFunctionSignature::exact(
            vec![DataType::Utf8, DataType::Utf8],
            DataType::Utf8,
        )]
    }
}

struct IntSubScalar;
impl VArrowScalar for IntSubScalar {
    type State = ();
    fn invoke(_: &(), input: RecordBatch) -> Result<Arc<dyn Array>, Box<dyn StdError>> {
        let mut out = Vec::with_capacity(input.num_rows());
        for i in 0..input.num_rows() {
            match (get_str_value(input.column(0), i)?, get_str_value(input.column(1), i)?) {
                (Some(a), Some(b)) => {
                    let ia = parse_canonical_int(&a)?;
                    let ib = parse_canonical_int(&b)?;
                    out.push(Some((ia - ib).to_string()));
                }
                _ => out.push(None),
            }
        }
        Ok(Arc::new(StringArray::from(out)))
    }
    fn signatures() -> Vec<ArrowFunctionSignature> {
        vec![ArrowFunctionSignature::exact(
            vec![DataType::Utf8, DataType::Utf8],
            DataType::Utf8,
        )]
    }
}

struct IntMulScalar;
impl VArrowScalar for IntMulScalar {
    type State = ();
    fn invoke(_: &(), input: RecordBatch) -> Result<Arc<dyn Array>, Box<dyn StdError>> {
        let mut out = Vec::with_capacity(input.num_rows());
        for i in 0..input.num_rows() {
            match (get_str_value(input.column(0), i)?, get_str_value(input.column(1), i)?) {
                (Some(a), Some(b)) => {
                    let ia = parse_canonical_int(&a)?;
                    let ib = parse_canonical_int(&b)?;
                    out.push(Some((ia * ib).to_string()));
                }
                _ => out.push(None),
            }
        }
        Ok(Arc::new(StringArray::from(out)))
    }
    fn signatures() -> Vec<ArrowFunctionSignature> {
        vec![ArrowFunctionSignature::exact(
            vec![DataType::Utf8, DataType::Utf8],
            DataType::Utf8,
        )]
    }
}

struct IntCmpScalar;
impl VArrowScalar for IntCmpScalar {
    type State = ();
    fn invoke(_: &(), input: RecordBatch) -> Result<Arc<dyn Array>, Box<dyn StdError>> {
        let mut out = Vec::with_capacity(input.num_rows());
        for i in 0..input.num_rows() {
            match (
                get_str_value(input.column(0), i)?,
                get_str_value(input.column(1), i)?,
                get_str_value(input.column(2), i)?,
            ) {
                (Some(op_s), Some(a), Some(b)) => {
                    let op = parse_cmp_op_str(&op_s)?;
                    let ia = parse_canonical_int(&a)?;
                    let ib = parse_canonical_int(&b)?;
                    out.push(Some(crate::arith::eval_cmp_op_int(op, &ia, &ib)));
                }
                _ => out.push(None),
            }
        }
        Ok(Arc::new(BooleanArray::from(out)))
    }
    fn signatures() -> Vec<ArrowFunctionSignature> {
        vec![ArrowFunctionSignature::exact(
            vec![DataType::Utf8, DataType::Utf8, DataType::Utf8],
            DataType::Boolean,
        )]
    }
}

struct IntCongrScalar;
impl VArrowScalar for IntCongrScalar {
    type State = ();
    fn invoke(_: &(), input: RecordBatch) -> Result<Arc<dyn Array>, Box<dyn StdError>> {
        let mut out = Vec::with_capacity(input.num_rows());
        for i in 0..input.num_rows() {
            match (
                get_str_value(input.column(0), i)?,
                get_str_value(input.column(1), i)?,
                get_str_value(input.column(2), i)?,
            ) {
                (Some(a), Some(m_s), Some(r_s)) => {
                    let ia = parse_canonical_int(&a)?;
                    let m = parse_canonical_int(&m_s)?;
                    if !m.is_positive() {
                        return Err(format!("non-positive modulus '{m_s}'").into());
                    }
                    let mut rem = ia % &m;
                    if rem.is_negative() {
                        rem += &m;
                    }
                    let target = parse_canonical_int(&r_s)?;
                    let mut t_norm = target % &m;
                    if t_norm.is_negative() {
                        t_norm += &m;
                    }
                    out.push(Some(rem == t_norm));
                }
                _ => out.push(None),
            }
        }
        Ok(Arc::new(BooleanArray::from(out)))
    }
    fn signatures() -> Vec<ArrowFunctionSignature> {
        vec![ArrowFunctionSignature::exact(
            vec![DataType::Utf8, DataType::Utf8, DataType::Utf8],
            DataType::Boolean,
        )]
    }
}

fn register_exact_udfs(conn: &Connection) -> Result<(), SqlExecError> {
    conn.register_scalar_function::<RatAddScalar>("crv_rat_add")
        .map_err(dberr)?;
    conn.register_scalar_function::<RatSubScalar>("crv_rat_sub")
        .map_err(dberr)?;
    conn.register_scalar_function::<RatMulScalar>("crv_rat_mul")
        .map_err(dberr)?;
    conn.register_scalar_function::<RatCmpScalar>("crv_rat_cmp")
        .map_err(dberr)?;
    conn.register_scalar_function::<RatWithinScalar>("crv_rat_within")
        .map_err(dberr)?;
    conn.register_scalar_function::<IntAddScalar>("crv_int_add")
        .map_err(dberr)?;
    conn.register_scalar_function::<IntSubScalar>("crv_int_sub")
        .map_err(dberr)?;
    conn.register_scalar_function::<IntMulScalar>("crv_int_mul")
        .map_err(dberr)?;
    conn.register_scalar_function::<IntCmpScalar>("crv_int_cmp")
        .map_err(dberr)?;
    conn.register_scalar_function::<IntCongrScalar>("crv_int_congr")
        .map_err(dberr)?;
    Ok(())
}

fn int_trace_times_in_data_domain(trace: &IntIndexedTrace) -> bool {
    if !trace.is_wf() {
        return false;
    }
    let mut adom = HashSet::new();
    for snap in trace.snapshots() {
        for (_, tuples) in snap.relations() {
            for t in tuples {
                for v in t {
                    adom.insert(canonical_int_str(v));
                }
            }
        }
    }
    (0..trace.snapshots().len()).all(|i| {
        let Some(g) = trace.base_idx().checked_add(i) else {
            return false;
        };
        adom.contains(&g.to_string())
    })
}

fn validate_real_trace(trace: &IndexedTrace, sep_tp: bool) -> Result<(), SqlExecError> {
    if !trace.is_wf() {
        return Err(SqlExecError::MalformedTrace(
            "real trace failed well-formedness check".to_owned(),
        ));
    }
    if sep_tp && !trace_times_in_data_domain(trace) {
        return Err(SqlExecError::TimesNotInDataDomain);
    }
    Ok(())
}

fn validate_int_trace(trace: &IntIndexedTrace, sep_tp: bool) -> Result<(), SqlExecError> {
    if !trace.is_wf() {
        return Err(SqlExecError::MalformedTrace(
            "integer trace failed well-formedness check".to_owned(),
        ));
    }
    if sep_tp && !int_trace_times_in_data_domain(trace) {
        return Err(SqlExecError::TimesNotInDataDomain);
    }
    Ok(())
}

fn create_base_schema(
    conn: &Connection,
    data_sql_ty: &str,
    ts_sql_ty: &str,
    rel_table: &RelSymbolTable,
    intervals: &[Interval],
    create_win_tables: bool,
) -> Result<(), SqlExecError> {
    conn.execute_batch("DROP TABLE IF EXISTS seed; DROP TABLE IF EXISTS ticks; DROP TABLE IF EXISTS adom;")
        .map_err(dberr)?;
    for (id, _) in rel_table.entries().iter().enumerate() {
        let tname = RelSymbolTable::table_name(id);
        conn.execute_batch(&format!("DROP TABLE IF EXISTS {tname};"))
            .map_err(dberr)?;
    }
    for iid in 0..intervals.len() {
        conn.execute_batch(&format!("DROP TABLE IF EXISTS win_{iid};"))
            .map_err(dberr)?;
    }

    conn.execute_batch(&format!(
        "CREATE TABLE seed (_seed BIGINT NOT NULL); \
         INSERT INTO seed VALUES (1); \
         CREATE TABLE ticks (pos BIGINT NOT NULL, ts {ts_sql_ty} NOT NULL, global_pos HUGEINT NOT NULL); \
         CREATE TABLE adom (val {data_sql_ty} NOT NULL);"
    ))
    .map_err(dberr)?;

    for (id, (_, arity)) in rel_table.entries().iter().enumerate() {
        let tname = RelSymbolTable::table_name(id);
        let mut cols = String::from("pos BIGINT NOT NULL");
        for k in 0..*arity {
            cols.push_str(&format!(", a_{k} {data_sql_ty} NOT NULL"));
        }
        conn.execute_batch(&format!("CREATE TABLE {tname} ({cols});"))
            .map_err(dberr)?;
    }

    if create_win_tables {
        for iid in 0..intervals.len() {
            conn.execute_batch(&format!(
                "CREATE TABLE win_{iid} (pos BIGINT NOT NULL, s_lo BIGINT NOT NULL, s_hi BIGINT NOT NULL, u_lo BIGINT NOT NULL, u_hi BIGINT NOT NULL);"
            ))
            .map_err(dberr)?;
        }
    }
    Ok(())
}

fn load_clock_win_tables(
    conn: &Connection,
    ts: &[ExactRat],
    pos_offset: usize,
    intervals: &[Interval],
) -> Result<(), SqlExecError> {
    for (iid, iv) in intervals.iter().enumerate() {
        let tname = format!("win_{iid}");
        conn.execute_batch(&format!("DELETE FROM {tname};")).map_err(dberr)?;
        let bounds = compute_clock_window_bounds(ts, iv);
        let mut app = conn.appender(&tname).map_err(dberr)?;
        for (idx, (slo, shi, ulo, uhi)) in bounds.into_iter().enumerate() {
            let p = (pos_offset + idx) as i64;
            let shift = |v: i64| if v >= 0 { v + pos_offset as i64 } else { -1 };
            app.append_row(params![p, shift(slo), shift(shi), shift(ulo), shift(uhi)])
                .map_err(dberr)?;
        }
        app.flush().map_err(dberr)?;
    }
    Ok(())
}

fn load_real_trace(
    conn: &Connection,
    trace: &IndexedTrace,
    rel_table: &RelSymbolTable,
    intervals: &[Interval],
    plan: &RealArithPlan,
    load_win_tables: bool,
) -> Result<(), SqlExecError> {
    let (data_ty, ts_ty) = match plan {
        RealArithPlan::ScaledHugeInt { .. } => ("HUGEINT", "HUGEINT"),
        RealArithPlan::ExactBigArith { .. } => ("VARCHAR", "VARCHAR"),
    };
    create_base_schema(conn, data_ty, ts_ty, rel_table, intervals, load_win_tables)?;

    // Ticks
    {
        let mut app = conn.appender("ticks").map_err(dberr)?;
        match plan {
            RealArithPlan::ScaledHugeInt { s_ts, .. } => {
                let s_big = BigInt::from(*s_ts);
                for (pos, ts) in trace.ts().iter().enumerate() {
                    let st = scale_rat_exact(ts, &s_big)
                        .and_then(|v| num_traits::ToPrimitive::to_i128(&v))
                        .ok_or_else(|| SqlExecError::DuckDb("scaled ts overflow".to_owned()))?;
                    let gpos = (trace.base_idx() + pos) as i128;
                    app.append_row(params![pos as i64, st, gpos]).map_err(dberr)?;
                }
            }
            RealArithPlan::ExactBigArith { .. } => {
                for (pos, ts) in trace.ts().iter().enumerate() {
                    let gpos = (trace.base_idx() + pos) as i128;
                    let ts_s = canonical_rat_str(ts);
                    app.append_row(params![pos as i64, ts_s, gpos]).map_err(dberr)?;
                }
            }
        }
        app.flush().map_err(dberr)?;
    }

    // Active domain (all data values from ALL relations in trace, even unmentioned; NEVER ts/pos/global_pos)
    // and per-relation fact tables (preserving duplicates via Appender).
    let mut fact_apps = Vec::with_capacity(rel_table.entries().len());
    for (id, _) in rel_table.entries().iter().enumerate() {
        let tname = RelSymbolTable::table_name(id);
        fact_apps.push(conn.appender(&tname).map_err(dberr)?);
    }

    match plan {
        RealArithPlan::ScaledHugeInt { s_data, .. } => {
            let s_big = BigInt::from(*s_data);
            let mut adom_set: HashSet<i128> = HashSet::new();
            for (pos, snap) in trace.snapshots().iter().enumerate() {
                for (rel_name, tuples) in snap.relations() {
                    for tuple in tuples {
                        let mut scaled_tuple = Vec::with_capacity(tuple.len());
                        for val in tuple {
                            let sv = scale_rat_exact(val, &s_big)
                                .and_then(|v| num_traits::ToPrimitive::to_i128(&v))
                                .ok_or_else(|| SqlExecError::DuckDb("scaled data overflow".to_owned()))?;
                            adom_set.insert(sv);
                            scaled_tuple.push(sv);
                        }
                        if let Some(id) = rel_table.id_of(rel_name, tuple.len()) {
                            let mut row_vals: Vec<Value> = Vec::with_capacity(1 + tuple.len());
                            row_vals.push(Value::BigInt(pos as i64));
                            for sv in scaled_tuple {
                                row_vals.push(Value::HugeInt(sv));
                            }
                            let refs: Vec<&dyn ToSql> = row_vals.iter().map(|v| v as &dyn ToSql).collect();
                            fact_apps[id].append_row(refs.as_slice()).map_err(dberr)?;
                        }
                    }
                }
            }
            let mut adom_app = conn.appender("adom").map_err(dberr)?;
            for v in adom_set {
                adom_app.append_row(params![v]).map_err(dberr)?;
            }
            adom_app.flush().map_err(dberr)?;
        }
        RealArithPlan::ExactBigArith { .. } => {
            let mut adom_set: HashSet<String> = HashSet::new();
            for (pos, snap) in trace.snapshots().iter().enumerate() {
                for (rel_name, tuples) in snap.relations() {
                    for tuple in tuples {
                        let mut canon_tuple = Vec::with_capacity(tuple.len());
                        for val in tuple {
                            let cs = canonical_rat_str(val);
                            adom_set.insert(cs.clone());
                            canon_tuple.push(cs);
                        }
                        if let Some(id) = rel_table.id_of(rel_name, tuple.len()) {
                            let mut row_vals: Vec<Value> = Vec::with_capacity(1 + tuple.len());
                            row_vals.push(Value::BigInt(pos as i64));
                            for cs in canon_tuple {
                                row_vals.push(Value::Text(cs));
                            }
                            let refs: Vec<&dyn ToSql> = row_vals.iter().map(|v| v as &dyn ToSql).collect();
                            fact_apps[id].append_row(refs.as_slice()).map_err(dberr)?;
                        }
                    }
                }
            }
            let mut adom_app = conn.appender("adom").map_err(dberr)?;
            for v in adom_set {
                adom_app.append_row(params![v]).map_err(dberr)?;
            }
            adom_app.flush().map_err(dberr)?;
        }
    }

    for mut app in fact_apps {
        app.flush().map_err(dberr)?;
    }

    if load_win_tables {
        load_clock_win_tables(conn, trace.ts(), 0, intervals)?;
    }
    Ok(())
}

fn load_int_trace(
    conn: &Connection,
    trace: &IntIndexedTrace,
    rel_table: &RelSymbolTable,
    intervals: &[Interval],
    plan: &IntArithPlan,
    load_win_tables: bool,
) -> Result<(), SqlExecError> {
    let (data_ty, ts_ty) = match plan {
        IntArithPlan::ScaledHugeInt { .. } => ("HUGEINT", "HUGEINT"),
        IntArithPlan::ExactBigArith { .. } => ("VARCHAR", "VARCHAR"),
    };
    create_base_schema(conn, data_ty, ts_ty, rel_table, intervals, load_win_tables)?;

    // Ticks
    {
        let mut app = conn.appender("ticks").map_err(dberr)?;
        match plan {
            IntArithPlan::ScaledHugeInt { s_ts, .. } => {
                let s_big = BigInt::from(*s_ts);
                for (pos, ts) in trace.ts().iter().enumerate() {
                    let st = scale_rat_exact(ts, &s_big)
                        .and_then(|v| num_traits::ToPrimitive::to_i128(&v))
                        .ok_or_else(|| SqlExecError::DuckDb("scaled ts overflow".to_owned()))?;
                    let gpos = (trace.base_idx() + pos) as i128;
                    app.append_row(params![pos as i64, st, gpos]).map_err(dberr)?;
                }
            }
            IntArithPlan::ExactBigArith { .. } => {
                for (pos, ts) in trace.ts().iter().enumerate() {
                    let gpos = (trace.base_idx() + pos) as i128;
                    let ts_s = canonical_rat_str(ts);
                    app.append_row(params![pos as i64, ts_s, gpos]).map_err(dberr)?;
                }
            }
        }
        app.flush().map_err(dberr)?;
    }

    let mut fact_apps = Vec::with_capacity(rel_table.entries().len());
    for (id, _) in rel_table.entries().iter().enumerate() {
        let tname = RelSymbolTable::table_name(id);
        fact_apps.push(conn.appender(&tname).map_err(dberr)?);
    }

    match plan {
        IntArithPlan::ScaledHugeInt { .. } => {
            let mut adom_set: HashSet<i128> = HashSet::new();
            for (pos, snap) in trace.snapshots().iter().enumerate() {
                for (rel_name, tuples) in snap.relations() {
                    for tuple in tuples {
                        let mut ivals = Vec::with_capacity(tuple.len());
                        for val in tuple {
                            let iv = num_traits::ToPrimitive::to_i128(&val.to_bigint())
                                .ok_or_else(|| SqlExecError::DuckDb("int overflow".to_owned()))?;
                            adom_set.insert(iv);
                            ivals.push(iv);
                        }
                        if let Some(id) = rel_table.id_of(rel_name, tuple.len()) {
                            let mut row_vals: Vec<Value> = Vec::with_capacity(1 + tuple.len());
                            row_vals.push(Value::BigInt(pos as i64));
                            for iv in ivals {
                                row_vals.push(Value::HugeInt(iv));
                            }
                            let refs: Vec<&dyn ToSql> = row_vals.iter().map(|v| v as &dyn ToSql).collect();
                            fact_apps[id].append_row(refs.as_slice()).map_err(dberr)?;
                        }
                    }
                }
            }
            let mut adom_app = conn.appender("adom").map_err(dberr)?;
            for v in adom_set {
                adom_app.append_row(params![v]).map_err(dberr)?;
            }
            adom_app.flush().map_err(dberr)?;
        }
        IntArithPlan::ExactBigArith { .. } => {
            let mut adom_set: HashSet<String> = HashSet::new();
            for (pos, snap) in trace.snapshots().iter().enumerate() {
                for (rel_name, tuples) in snap.relations() {
                    for tuple in tuples {
                        let mut canon_tuple = Vec::with_capacity(tuple.len());
                        for val in tuple {
                            let cs = canonical_int_str(val);
                            adom_set.insert(cs.clone());
                            canon_tuple.push(cs);
                        }
                        if let Some(id) = rel_table.id_of(rel_name, tuple.len()) {
                            let mut row_vals: Vec<Value> = Vec::with_capacity(1 + tuple.len());
                            row_vals.push(Value::BigInt(pos as i64));
                            for cs in canon_tuple {
                                row_vals.push(Value::Text(cs));
                            }
                            let refs: Vec<&dyn ToSql> = row_vals.iter().map(|v| v as &dyn ToSql).collect();
                            fact_apps[id].append_row(refs.as_slice()).map_err(dberr)?;
                        }
                    }
                }
            }
            let mut adom_app = conn.appender("adom").map_err(dberr)?;
            for v in adom_set {
                adom_app.append_row(params![v]).map_err(dberr)?;
            }
            adom_app.flush().map_err(dberr)?;
        }
    }

    for mut app in fact_apps {
        app.flush().map_err(dberr)?;
    }

    if load_win_tables {
        load_clock_win_tables(conn, trace.ts(), 0, intervals)?;
    }
    Ok(())
}

fn exec_cte_steps(
    conn: &Connection,
    steps: &[(String, String)],
    root: &str,
    pos_filter: Option<(usize, usize)>,
) -> Result<Vec<usize>, SqlExecError> {
    // DuckDB v2.0.1's SQL binder scales superlinearly on deep multi-CTE `WITH` DAGs
    // (e.g. 41 CTEs: ~11.8s as `WITH` vs ~0.4s as sequential `TEMP TABLE`s in debug builds).
    // Execute each step once as a session-local temp table (preserving exact set semantics)
    // and drop all temporary steps immediately after reading the final distinct positions.
    let mut created = Vec::with_capacity(steps.len());
    for (name, sql) in steps {
        let stmt = format!("CREATE OR REPLACE TEMP TABLE {name} AS {sql}");
        conn.execute_batch(&stmt).map_err(dberr)?;
        created.push(name.as_str());
    }
    let final_sql = match pos_filter {
        Some((lo, hi)) => format!(
            "SELECT DISTINCT pos FROM {root} WHERE pos >= {lo} AND pos < {hi} ORDER BY pos"
        ),
        None => format!("SELECT DISTINCT pos FROM {root} ORDER BY pos"),
    };
    let res = query_positions_sql(conn, &final_sql);
    for name in created.into_iter().rev() {
        let _ = conn.execute_batch(&format!("DROP TABLE IF EXISTS {name};"));
    }
    res
}

fn query_positions_sql(conn: &Connection, sql: &str) -> Result<Vec<usize>, SqlExecError> {
    let mut stmt = conn.prepare(sql).map_err(dberr)?;
    let mut rows = stmt.query([]).map_err(dberr)?;
    let mut out = Vec::new();
    while let Some(row) = rows.next().map_err(dberr)? {
        let p: i64 = row.get(0).map_err(dberr)?;
        if p < 0 {
            return Err(SqlExecError::DuckDb(format!("negative position returned: {p}")));
        }
        out.push(p as usize);
    }
    Ok(out)
}

fn positions_to_bools(positions: &[usize], len: usize) -> Result<Vec<bool>, SqlExecError> {
    let mut out = vec![false; len];
    for &p in positions {
        if p >= len {
            return Err(SqlExecError::DuckDb(format!(
                "query returned out-of-bounds position {p} for trace length {len}"
            )));
        }
        out[p] = true;
    }
    Ok(out)
}

/// Safe-Rust DuckDB execution engine with `temp_directory` locked under the workspace `.tmp/`.
pub struct DuckDbEngine {
    conn: Connection,
    threads: usize,
    temp_dir: PathBuf,
}

impl Drop for DuckDbEngine {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.temp_dir);
    }
}

impl DuckDbEngine {
    pub fn new_in_memory(threads: usize) -> Result<Self, SqlExecError> {
        let t = threads.max(1);
        let temp_dir = alloc_duckdb_temp_dir()?;
        let conn = Connection::open_in_memory().map_err(dberr)?;
        let temp_sql = sql_quote_str(&temp_dir.to_string_lossy());
        conn.execute_batch(&format!(
            "SET temp_directory = {temp_sql}; SET threads = {t}; SET preserve_insertion_order = false;"
        ))
        .map_err(dberr)?;
        register_exact_udfs(&conn)?;
        Ok(Self {
            conn,
            threads: t,
            temp_dir,
        })
    }

    pub fn duckdb_version(&self) -> Result<String, SqlExecError> {
        self.conn
            .query_row("SELECT version()", [], |row| row.get(0))
            .map_err(dberr)
    }

    pub fn exec_sql(&self, sql: &str) -> Result<(), SqlExecError> {
        self.conn.execute_batch(sql).map_err(dberr)
    }

    pub fn query_bools(&self, sql: &str) -> Result<Vec<bool>, SqlExecError> {
        let mut stmt = self.conn.prepare(sql).map_err(dberr)?;
        let mut rows = stmt.query([]).map_err(dberr)?;
        let mut out = Vec::new();
        while let Some(row) = rows.next().map_err(dberr)? {
            let b: bool = row.get(0).map_err(dberr)?;
            out.push(b);
        }
        Ok(out)
    }

    pub fn append_rows_ts_id_str_bool(
        &self,
        table: &str,
        rows: &[(i64, i64, &str, bool)],
    ) -> Result<(), SqlExecError> {
        let mut app = self.conn.appender(table).map_err(dberr)?;
        for &(ts, id, s, b) in rows {
            app.append_row(params![ts, id, s, b]).map_err(dberr)?;
        }
        app.flush().map_err(dberr)
    }

    pub fn query_real_positions(
        &mut self,
        prog: &RealSqlProgram,
        trace: &IndexedTrace,
        mode: SqlPlanMode,
    ) -> Result<(Vec<usize>, SqlEvalStats), SqlExecError> {
        self.query_real_positions_with_tier(prog, trace, mode, None)
    }

    pub fn query_real_positions_with_tier(
        &mut self,
        prog: &RealSqlProgram,
        trace: &IndexedTrace,
        mode: SqlPlanMode,
        forced_tier: Option<SqlArithTier>,
    ) -> Result<(Vec<usize>, SqlEvalStats), SqlExecError> {
        validate_real_trace(trace, prog.sep_tp())?;
        let t0 = Instant::now();
        // In Optimized mode, check `orig` directly for a certified `ScaledHugeInt` Layer 2/3 plan
        // before falling back to `collapsed`'s `arith_plan` (upstream NRA collapse can introduce
        // >128-bit synthetic bounds even when `orig` fits easily in `HUGEINT`).
        let orig_fast = if matches!(mode, SqlPlanMode::Optimized)
            && forced_tier != Some(SqlArithTier::ExactBigArith)
        {
            try_orig_real_scaled_plan(prog.orig(), prog.env(), trace).and_then(|(op, os)| {
                crate::opt_plan::try_emit_real_opt_plan(
                    prog.orig(),
                    &op,
                    prog.rel_table(),
                    prog.intervals(),
                    Some(&os),
                )
                .map(|steps_root| (op, os, steps_root))
            })
        } else {
            None
        };

        let (arith_plan, steps, root, sql_text, load_win) = if let Some((op, _os, (steps, root))) = orig_fast {
            let defs = steps
                .iter()
                .map(|(n, q)| format!("{n} AS (\n  {q}\n)"))
                .collect::<Vec<_>>()
                .join(",\n");
            let sql_text = format!("WITH\n{defs}\nSELECT DISTINCT pos FROM {root} ORDER BY pos");
            (op, steps, root, sql_text, false)
        } else {
            let ap = plan_real_arith(prog.collapsed_formula(), prog.env(), Some(trace), forced_tier);
            let lw = matches!(mode, SqlPlanMode::Optimized)
                && matches!(ap.tier(), SqlArithTier::ExactBigArith);
            let ts = if matches!(mode, SqlPlanMode::Optimized) {
                OptTraceStats::from_real_trace(trace, &ap)
            } else {
                None
            };
            let (steps, root) = prog.render_steps(&ap, mode, ts.as_ref());
            let sql_text = prog.render_query(&ap, mode, ts.as_ref());
            (ap, steps, root, sql_text, lw)
        };
        load_real_trace(
            &self.conn,
            trace,
            prog.rel_table(),
            prog.intervals(),
            &arith_plan,
            load_win,
        )?;
        let load_ns = t0.elapsed().as_nanos();

        let t1 = Instant::now();
        let positions = exec_cte_steps(&self.conn, &steps, &root, None)?;
        let query_ns = t1.elapsed().as_nanos();
        let total_ns = t0.elapsed().as_nanos();

        Ok((
            positions,
            SqlEvalStats {
                plan_mode: mode,
                arith_tier: arith_plan.tier(),
                threads: self.threads,
                load_ns,
                query_ns,
                total_ns,
                sql_text,
            },
        ))
    }

    pub fn eval_real_trace(
        &mut self,
        prog: &RealSqlProgram,
        trace: &IndexedTrace,
        mode: SqlPlanMode,
    ) -> Result<(Vec<bool>, SqlEvalStats), SqlExecError> {
        let (positions, stats) = self.query_real_positions(prog, trace, mode)?;
        let bools = positions_to_bools(&positions, trace.ts().len())?;
        Ok((bools, stats))
    }

    pub fn eval_real_trace_with_tier(
        &mut self,
        prog: &RealSqlProgram,
        trace: &IndexedTrace,
        mode: SqlPlanMode,
        forced_tier: Option<SqlArithTier>,
    ) -> Result<(Vec<bool>, SqlEvalStats), SqlExecError> {
        let (positions, stats) = self.query_real_positions_with_tier(prog, trace, mode, forced_tier)?;
        let bools = positions_to_bools(&positions, trace.ts().len())?;
        Ok((bools, stats))
    }

    pub fn eval_real_window(
        &mut self,
        prog: &RealSqlProgram,
        trace: &IndexedTrace,
        anchor: usize,
        mode: SqlPlanMode,
    ) -> Result<bool, SqlExecError> {
        validate_real_trace(trace, prog.sep_tp())?;
        if anchor >= trace.ts().len() {
            return Err(SqlExecError::OutOfBoundsAnchor {
                anchor,
                len: trace.ts().len(),
            });
        }
        let (dm, dp) = require_window_locality_real(prog)?;
        let (slice, local_anchor) = trace.slice_trace(anchor, &dm, &dp);
        let (positions, _) = self.query_real_positions(prog, &slice, mode)?;
        Ok(positions.binary_search(&local_anchor).is_ok())
    }

    pub fn query_int_positions(
        &mut self,
        prog: &IntSqlProgram,
        trace: &IntIndexedTrace,
        mode: SqlPlanMode,
    ) -> Result<(Vec<usize>, SqlEvalStats), SqlExecError> {
        self.query_int_positions_with_tier(prog, trace, mode, None)
    }

    pub fn query_int_positions_with_tier(
        &mut self,
        prog: &IntSqlProgram,
        trace: &IntIndexedTrace,
        mode: SqlPlanMode,
        forced_tier: Option<SqlArithTier>,
    ) -> Result<(Vec<usize>, SqlEvalStats), SqlExecError> {
        validate_int_trace(trace, prog.sep_tp())?;
        let t0 = Instant::now();
        let orig_fast = if matches!(mode, SqlPlanMode::Optimized)
            && forced_tier != Some(SqlArithTier::ExactBigArith)
        {
            try_orig_int_scaled_plan(prog.orig(), prog.env(), trace).and_then(|(op, os)| {
                crate::opt_plan::try_emit_int_opt_plan(
                    prog.orig(),
                    &op,
                    prog.rel_table(),
                    prog.intervals(),
                    Some(&os),
                )
                .map(|steps_root| (op, os, steps_root))
            })
        } else {
            None
        };

        let (arith_plan, steps, root, sql_text, load_win) = if let Some((op, _os, (steps, root))) = orig_fast {
            let defs = steps
                .iter()
                .map(|(n, q)| format!("{n} AS (\n  {q}\n)"))
                .collect::<Vec<_>>()
                .join(",\n");
            let sql_text = format!("WITH\n{defs}\nSELECT DISTINCT pos FROM {root} ORDER BY pos");
            (op, steps, root, sql_text, false)
        } else {
            let ap = plan_int_arith(prog.collapsed_formula(), prog.env(), Some(trace), forced_tier);
            let lw = matches!(mode, SqlPlanMode::Optimized)
                && matches!(ap.tier(), SqlArithTier::ExactBigArith);
            let ts = if matches!(mode, SqlPlanMode::Optimized) {
                OptTraceStats::from_int_trace(trace, &ap)
            } else {
                None
            };
            let (steps, root) = prog.render_steps(&ap, mode, ts.as_ref());
            let sql_text = prog.render_query(&ap, mode, ts.as_ref());
            (ap, steps, root, sql_text, lw)
        };
        load_int_trace(
            &self.conn,
            trace,
            prog.rel_table(),
            prog.intervals(),
            &arith_plan,
            load_win,
        )?;
        let load_ns = t0.elapsed().as_nanos();

        let t1 = Instant::now();
        let positions = exec_cte_steps(&self.conn, &steps, &root, None)?;
        let query_ns = t1.elapsed().as_nanos();
        let total_ns = t0.elapsed().as_nanos();

        Ok((
            positions,
            SqlEvalStats {
                plan_mode: mode,
                arith_tier: arith_plan.tier(),
                threads: self.threads,
                load_ns,
                query_ns,
                total_ns,
                sql_text,
            },
        ))
    }

    pub fn eval_int_trace(
        &mut self,
        prog: &IntSqlProgram,
        trace: &IntIndexedTrace,
        mode: SqlPlanMode,
    ) -> Result<(Vec<bool>, SqlEvalStats), SqlExecError> {
        let (positions, stats) = self.query_int_positions(prog, trace, mode)?;
        let bools = positions_to_bools(&positions, trace.ts().len())?;
        Ok((bools, stats))
    }

    pub fn eval_int_trace_with_tier(
        &mut self,
        prog: &IntSqlProgram,
        trace: &IntIndexedTrace,
        mode: SqlPlanMode,
        forced_tier: Option<SqlArithTier>,
    ) -> Result<(Vec<bool>, SqlEvalStats), SqlExecError> {
        let (positions, stats) = self.query_int_positions_with_tier(prog, trace, mode, forced_tier)?;
        let bools = positions_to_bools(&positions, trace.ts().len())?;
        Ok((bools, stats))
    }

    pub fn eval_int_window(
        &mut self,
        prog: &IntSqlProgram,
        trace: &IntIndexedTrace,
        anchor: usize,
        mode: SqlPlanMode,
    ) -> Result<bool, SqlExecError> {
        validate_int_trace(trace, prog.sep_tp())?;
        if anchor >= trace.ts().len() {
            return Err(SqlExecError::OutOfBoundsAnchor {
                anchor,
                len: trace.ts().len(),
            });
        }
        let (dm, dp) = require_window_locality_int(prog)?;
        let (slice, local_anchor) = trace.slice_trace(anchor, &dm, &dp);
        let (positions, _) = self.query_int_positions(prog, &slice, mode)?;
        Ok(positions.binary_search(&local_anchor).is_ok())
    }
}

fn require_window_locality_real(prog: &RealSqlProgram) -> Result<(ExactRat, ExactRat), SqlExecError> {
    if !prog.orig_all_wf() {
        return Err(SqlExecError::MalformedTrace(
            "window evaluation requires well-formed formula".to_owned(),
        ));
    }
    if !prog.event_guarded_adom() {
        return Err(SqlExecError::MalformedTrace(
            "window evaluation requires EventGuardedAdom formula".to_owned(),
        ));
    }
    let zero = ExactRat::zero();
    let dm = prog.past_horizon().ok_or_else(|| {
        SqlExecError::MalformedTrace("window evaluation requires finite past horizon".to_owned())
    })?;
    let dp = prog.future_horizon().ok_or_else(|| {
        SqlExecError::MalformedTrace("window evaluation requires finite future horizon".to_owned())
    })?;
    if !dm.ge_rat_compat(&zero) || !dp.ge_rat_compat(&zero) {
        return Err(SqlExecError::MalformedTrace(
            "window evaluation requires non-negative horizons".to_owned(),
        ));
    }
    Ok((dm, dp))
}

fn require_window_locality_int(prog: &IntSqlProgram) -> Result<(ExactRat, ExactRat), SqlExecError> {
    if !prog.orig_all_wf() {
        return Err(SqlExecError::MalformedTrace(
            "window evaluation requires well-formed formula".to_owned(),
        ));
    }
    if !prog.event_guarded_adom() {
        return Err(SqlExecError::MalformedTrace(
            "window evaluation requires EventGuardedAdom formula".to_owned(),
        ));
    }
    let zero = ExactRat::zero();
    let dm = prog.past_horizon().ok_or_else(|| {
        SqlExecError::MalformedTrace("window evaluation requires finite past horizon".to_owned())
    })?;
    let dp = prog.future_horizon().ok_or_else(|| {
        SqlExecError::MalformedTrace("window evaluation requires finite future horizon".to_owned())
    })?;
    if !dm.ge_rat_compat(&zero) || !dp.ge_rat_compat(&zero) {
        return Err(SqlExecError::MalformedTrace(
            "window evaluation requires non-negative horizons".to_owned(),
        ));
    }
    Ok((dm, dp))
}

trait GeRatCompat {
    fn ge_rat_compat(&self, rhs: &Self) -> bool;
}

impl GeRatCompat for ExactRat {
    fn ge_rat_compat(&self, rhs: &Self) -> bool {
        rhs.le_rat(self)
    }
}

/// Micro-batch streaming monitor for past-only bounded-horizon real formulas.
pub struct DuckDbRealStreamMonitor {
    prog: RealSqlProgram,
    past_horizon: ExactRat,
    engine: DuckDbEngine,
    plan: RealArithPlan,
    tables_ready: bool,
    retained: VecDeque<(ExactRat, Snapshot, usize)>,
    adom_counts_i128: HashMap<i128, usize>,
    adom_counts_str: HashMap<String, usize>,
    max_abs_ts_scaled: BigInt,
    max_abs_data_scaled: BigInt,
    last_ts: Option<ExactRat>,
    next_global_pos: usize,
}

impl DuckDbRealStreamMonitor {
    pub fn try_new(prog: RealSqlProgram, threads: usize) -> Result<Self, SqlExecError> {
        if !prog.is_past_only() {
            return Err(SqlExecError::MalformedTrace(
                "streaming monitor requires a past-only formula".to_owned(),
            ));
        }
        let past_horizon = prog.past_horizon().ok_or_else(|| {
            SqlExecError::MalformedTrace(
                "streaming monitor requires a finite past horizon".to_owned(),
            )
        })?;
        let zero = ExactRat::zero();
        if !exact_rat_is_wf(&past_horizon) || !zero.le_rat(&past_horizon) {
            return Err(SqlExecError::MalformedTrace(
                "streaming monitor requires a well-formed non-negative past horizon".to_owned(),
            ));
        }
        if !prog.event_guarded_adom() {
            return Err(SqlExecError::MalformedTrace(
                "streaming monitor requires EventGuardedAdom formula".to_owned(),
            ));
        }
        let engine = DuckDbEngine::new_in_memory(threads)?;
        let plan = plan_real_arith(prog.collapsed_formula(), prog.env(), None, None);
        Ok(Self {
            prog,
            past_horizon,
            engine,
            plan,
            tables_ready: false,
            retained: VecDeque::new(),
            adom_counts_i128: HashMap::new(),
            adom_counts_str: HashMap::new(),
            max_abs_ts_scaled: BigInt::zero(),
            max_abs_data_scaled: BigInt::zero(),
            last_ts: None,
            next_global_pos: 0,
        })
    }

    fn rebuild_retained_tables(&mut self, forced_tier: Option<SqlArithTier>) -> Result<(), SqlExecError> {
        let ts: Vec<ExactRat> = self.retained.iter().map(|(t, _, _)| t.clone()).collect();
        let snaps: Vec<Snapshot> = self.retained.iter().map(|(_, s, _)| s.clone()).collect();
        let base_idx = self.retained.front().map(|(_, _, p)| *p).unwrap_or(0);
        let trace = IndexedTrace::try_new(ts, snaps, base_idx)
            .ok_or_else(|| SqlExecError::MalformedTrace("retained window invalid".to_owned()))?;
        let new_plan = plan_real_arith(
            self.prog.collapsed_formula(),
            self.prog.env(),
            Some(&trace),
            forced_tier,
        );
        let is_exact = matches!(new_plan.tier(), SqlArithTier::ExactBigArith);
        let (data_ty, ts_ty) = if is_exact {
            ("VARCHAR", "VARCHAR")
        } else {
            ("HUGEINT", "HUGEINT")
        };
        create_base_schema(
            &self.engine.conn,
            data_ty,
            ts_ty,
            self.prog.rel_table(),
            self.prog.intervals(),
            is_exact,
        )?;
        self.adom_counts_i128.clear();
        self.adom_counts_str.clear();
        self.max_abs_ts_scaled = BigInt::zero();
        self.max_abs_data_scaled = BigInt::zero();
        self.plan = new_plan;
        self.tables_ready = true;

        let items: Vec<(ExactRat, Snapshot, usize)> = self.retained.iter().cloned().collect();
        self.append_items_to_duckdb(&items)?;
        if is_exact {
            let ts_vec: Vec<ExactRat> = self.retained.iter().map(|(t, _, _)| t.clone()).collect();
            load_clock_win_tables(&self.engine.conn, &ts_vec, base_idx, self.prog.intervals())?;
        }
        Ok(())
    }

    fn append_items_to_duckdb(&mut self, items: &[(ExactRat, Snapshot, usize)]) -> Result<(), SqlExecError> {
        let mut tick_app = self.engine.conn.appender("ticks").map_err(dberr)?;
        let mut fact_apps = Vec::with_capacity(self.prog.rel_table().entries().len());
        for (id, _) in self.prog.rel_table().entries().iter().enumerate() {
            let tname = RelSymbolTable::table_name(id);
            fact_apps.push(self.engine.conn.appender(&tname).map_err(dberr)?);
        }
        let mut new_adom_i128 = Vec::new();
        let mut new_adom_str = Vec::new();

        match &self.plan {
            RealArithPlan::ScaledHugeInt { s_data, s_ts, .. } => {
                let s_d = BigInt::from(*s_data);
                let s_t = BigInt::from(*s_ts);
                for (ts, snap, gpos) in items {
                    let st = scale_rat_exact(ts, &s_t)
                        .and_then(|v| num_traits::ToPrimitive::to_i128(&v))
                        .ok_or_else(|| SqlExecError::DuckDb("scaled ts overflow".to_owned()))?;
                    tick_app
                        .append_row(params![*gpos as i64, st, *gpos as i128])
                        .map_err(dberr)?;
                    let abs_t = BigInt::from(st).abs();
                    if abs_t > self.max_abs_ts_scaled {
                        self.max_abs_ts_scaled = abs_t;
                    }
                    for (rel_name, tuples) in snap.relations() {
                        for tuple in tuples {
                            let mut scaled = Vec::with_capacity(tuple.len());
                            for val in tuple {
                                let sv = scale_rat_exact(val, &s_d)
                                    .and_then(|v| num_traits::ToPrimitive::to_i128(&v))
                                    .ok_or_else(|| SqlExecError::DuckDb("scaled data overflow".to_owned()))?;
                                let abs_d = BigInt::from(sv).abs();
                                if abs_d > self.max_abs_data_scaled {
                                    self.max_abs_data_scaled = abs_d;
                                }
                                let entry = self.adom_counts_i128.entry(sv).or_insert(0);
                                if *entry == 0 {
                                    new_adom_i128.push(sv);
                                }
                                *entry += 1;
                                scaled.push(sv);
                            }
                            if let Some(id) = self.prog.rel_table().id_of(rel_name, tuple.len()) {
                                let mut vals = Vec::with_capacity(1 + tuple.len());
                                vals.push(Value::BigInt(*gpos as i64));
                                for sv in scaled {
                                    vals.push(Value::HugeInt(sv));
                                }
                                let refs: Vec<&dyn ToSql> = vals.iter().map(|v| v as &dyn ToSql).collect();
                                fact_apps[id].append_row(refs.as_slice()).map_err(dberr)?;
                            }
                        }
                    }
                }
            }
            RealArithPlan::ExactBigArith { .. } => {
                for (ts, snap, gpos) in items {
                    let ts_s = canonical_rat_str(ts);
                    tick_app
                        .append_row(params![*gpos as i64, ts_s, *gpos as i128])
                        .map_err(dberr)?;
                    for (rel_name, tuples) in snap.relations() {
                        for tuple in tuples {
                            let mut canon = Vec::with_capacity(tuple.len());
                            for val in tuple {
                                let cs = canonical_rat_str(val);
                                let entry = self.adom_counts_str.entry(cs.clone()).or_insert(0);
                                if *entry == 0 {
                                    new_adom_str.push(cs.clone());
                                }
                                *entry += 1;
                                canon.push(cs);
                            }
                            if let Some(id) = self.prog.rel_table().id_of(rel_name, tuple.len()) {
                                let mut vals = Vec::with_capacity(1 + tuple.len());
                                vals.push(Value::BigInt(*gpos as i64));
                                for cs in canon {
                                    vals.push(Value::Text(cs));
                                }
                                let refs: Vec<&dyn ToSql> = vals.iter().map(|v| v as &dyn ToSql).collect();
                                fact_apps[id].append_row(refs.as_slice()).map_err(dberr)?;
                            }
                        }
                    }
                }
            }
        }
        tick_app.flush().map_err(dberr)?;
        for mut app in fact_apps {
            app.flush().map_err(dberr)?;
        }
        if !new_adom_i128.is_empty() || !new_adom_str.is_empty() {
            let mut adom_app = self.engine.conn.appender("adom").map_err(dberr)?;
            for v in new_adom_i128 {
                adom_app.append_row(params![v]).map_err(dberr)?;
            }
            for v in new_adom_str {
                adom_app.append_row(params![v]).map_err(dberr)?;
            }
            adom_app.flush().map_err(dberr)?;
        }
        Ok(())
    }

    fn batch_fits_current_plan(&self, batch: &[(ExactRat, Snapshot, usize)]) -> bool {
        let RealArithPlan::ScaledHugeInt { s_data, s_ts, .. } = &self.plan else {
            return true;
        };
        let s_d = BigInt::from(*s_data);
        let s_t = BigInt::from(*s_ts);
        let mut max_t = self.max_abs_ts_scaled.clone();
        let mut max_d = self.max_abs_data_scaled.clone();
        let mut max_p = 0usize;
        for (ts, snap, gpos) in batch {
            let Some(st) = scale_rat_exact(ts, &s_t) else {
                return false;
            };
            max_t = max_t.max(st.abs());
            for (_, tuples) in snap.relations() {
                for tuple in tuples {
                    for val in tuple {
                        let Some(sv) = scale_rat_exact(val, &s_d) else {
                            return false;
                        };
                        max_d = max_d.max(sv.abs());
                    }
                }
            }
            max_p = max_p.max(*gpos);
        }
        real_batch_fits_plan(
            self.prog.collapsed_formula(),
            self.prog.env(),
            &self.plan,
            &max_t,
            &max_d,
            max_p,
        )
    }

    pub fn step_batch(&mut self, events: &[(ExactRat, Snapshot)]) -> Result<(Vec<bool>, u128), SqlExecError> {
        let t0 = Instant::now();
        if events.is_empty() {
            return Ok((Vec::new(), t0.elapsed().as_nanos()));
        }
        let mut prev = self.last_ts.clone();
        for (ts, snap) in events {
            if !exact_rat_is_wf(ts) || !snap.is_wf() {
                return Err(SqlExecError::MalformedTrace(
                    "stream batch contains non-well-formed rational".to_owned(),
                ));
            }
            if let Some(ref p) = prev {
                if !p.le_rat(ts) {
                    return Err(SqlExecError::MalformedTrace(
                        "stream timestamps must be non-decreasing".to_owned(),
                    ));
                }
            }
            prev = Some(ts.clone());
        }

        let batch_start = self.next_global_pos;
        let batch_end = batch_start.checked_add(events.len()).ok_or_else(|| {
            SqlExecError::MalformedTrace("global event index overflow".to_owned())
        })?;
        let mut new_items = Vec::with_capacity(events.len());
        for (i, (ts, snap)) in events.iter().enumerate() {
            new_items.push((ts.clone(), snap.clone(), batch_start + i));
        }

        if self.prog.sep_tp() {
            // Validate every global_pos in retained + batch exists in retained + batch data domain.
            let mut dom_set = HashSet::new();
            for (_, snap, _) in self.retained.iter().chain(new_items.iter()) {
                for (_, tuples) in snap.relations() {
                    for t in tuples {
                        for v in t {
                            dom_set.insert(canonical_rat_str(v));
                        }
                    }
                }
            }
            for (_, _, gpos) in self.retained.iter().chain(new_items.iter()) {
                if !dom_set.contains(&format!("{gpos}/1")) {
                    return Err(SqlExecError::TimesNotInDataDomain);
                }
            }
        }

        for item in &new_items {
            self.retained.push_back(item.clone());
        }
        self.next_global_pos = batch_end;
        self.last_ts = prev;

        if !self.tables_ready || !self.batch_fits_current_plan(&new_items) {
            self.rebuild_retained_tables(None)?;
        } else {
            self.append_items_to_duckdb(&new_items)?;
            if matches!(self.plan.tier(), SqlArithTier::ExactBigArith) {
                let base_idx = self.retained.front().map(|(_, _, p)| *p).unwrap_or(0);
                let ts_vec: Vec<ExactRat> = self.retained.iter().map(|(t, _, _)| t.clone()).collect();
                load_clock_win_tables(&self.engine.conn, &ts_vec, base_idx, self.prog.intervals())?;
            }
        }

        let trace_stats = if matches!(self.plan.tier(), SqlArithTier::ScaledHugeInt) {
            let mut mono = true;
            let mut prev_t: Option<&ExactRat> = None;
            for (t, _, _) in &self.retained {
                if let Some(pt) = prev_t {
                    if !pt.lt_rat(t) {
                        mono = false;
                        break;
                    }
                }
                prev_t = Some(t);
            }
            Some(OptTraceStats {
                strictly_mono_ts: mono,
                max_abs_data_scaled: self.max_abs_data_scaled.clone(),
                max_abs_ts_scaled: self.max_abs_ts_scaled.clone(),
            })
        } else {
            None
        };
        let (steps, root) =
            self.prog
                .render_steps(&self.plan, SqlPlanMode::Optimized, trace_stats.as_ref());
        let hits = exec_cte_steps(&self.engine.conn, &steps, &root, Some((batch_start, batch_end)))?;
        let mut verdicts = vec![false; events.len()];
        for h in hits {
            verdicts[h - batch_start] = true;
        }

        // Evict rows strictly older than `last_ts - past_horizon` (keeping equal-timestamp ties).
        let cutoff_ts = self.last_ts.as_ref().unwrap().sub(&self.past_horizon);
        let mut evicted_snaps = Vec::new();
        while let Some((front_ts, _, _)) = self.retained.front() {
            if front_ts.lt_rat(&cutoff_ts) {
                let (_, snap, _) = self.retained.pop_front().unwrap();
                evicted_snaps.push(snap);
            } else {
                break;
            }
        }
        if !evicted_snaps.is_empty() {
            let new_min_pos = self.retained.front().map(|(_, _, p)| *p).unwrap_or(batch_end);
            self.engine
                .conn
                .execute_batch(&format!("DELETE FROM ticks WHERE pos < {new_min_pos};"))
                .map_err(dberr)?;
            for (id, _) in self.prog.rel_table().entries().iter().enumerate() {
                let tname = RelSymbolTable::table_name(id);
                self.engine
                    .conn
                    .execute_batch(&format!("DELETE FROM {tname} WHERE pos < {new_min_pos};"))
                    .map_err(dberr)?;
            }
            match &self.plan {
                RealArithPlan::ScaledHugeInt { s_data, .. } => {
                    let s_d = BigInt::from(*s_data);
                    let mut dead = Vec::new();
                    for snap in &evicted_snaps {
                        for (_, tuples) in snap.relations() {
                            for tuple in tuples {
                                for val in tuple {
                                    if let Some(sv) = scale_rat_exact(val, &s_d)
                                        .and_then(|v| num_traits::ToPrimitive::to_i128(&v))
                                    {
                                        if let Some(cnt) = self.adom_counts_i128.get_mut(&sv) {
                                            *cnt -= 1;
                                            if *cnt == 0 {
                                                self.adom_counts_i128.remove(&sv);
                                                dead.push(sv);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    for dv in dead {
                        self.engine
                            .conn
                            .execute_batch(&format!("DELETE FROM adom WHERE val = CAST({dv} AS HUGEINT);"))
                            .map_err(dberr)?;
                    }
                }
                RealArithPlan::ExactBigArith { .. } => {
                    let mut dead = Vec::new();
                    for snap in &evicted_snaps {
                        for (_, tuples) in snap.relations() {
                            for tuple in tuples {
                                for val in tuple {
                                    let cs = canonical_rat_str(val);
                                    if let Some(cnt) = self.adom_counts_str.get_mut(&cs) {
                                        *cnt -= 1;
                                        if *cnt == 0 {
                                            self.adom_counts_str.remove(&cs);
                                            dead.push(cs);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    for dv in dead {
                        self.engine
                            .conn
                            .execute_batch(&format!("DELETE FROM adom WHERE val = {};", sql_quote_str(&dv)))
                            .map_err(dberr)?;
                    }
                }
            }
        }

        Ok((verdicts, t0.elapsed().as_nanos()))
    }
}

/// Micro-batch streaming monitor for past-only bounded-horizon integer formulas.
pub struct DuckDbIntStreamMonitor {
    prog: IntSqlProgram,
    past_horizon: ExactRat,
    engine: DuckDbEngine,
    plan: IntArithPlan,
    tables_ready: bool,
    retained: VecDeque<(ExactRat, IntSnapshot, usize)>,
    adom_counts_i128: HashMap<i128, usize>,
    adom_counts_str: HashMap<String, usize>,
    max_abs_ts_scaled: BigInt,
    max_abs_data: BigInt,
    last_ts: Option<ExactRat>,
    next_global_pos: usize,
}

impl DuckDbIntStreamMonitor {
    pub fn try_new(prog: IntSqlProgram, threads: usize) -> Result<Self, SqlExecError> {
        if !prog.is_past_only() {
            return Err(SqlExecError::MalformedTrace(
                "streaming monitor requires a past-only formula".to_owned(),
            ));
        }
        let past_horizon = prog.past_horizon().ok_or_else(|| {
            SqlExecError::MalformedTrace(
                "streaming monitor requires a finite past horizon".to_owned(),
            )
        })?;
        let zero = ExactRat::zero();
        if !exact_rat_is_wf(&past_horizon) || !zero.le_rat(&past_horizon) {
            return Err(SqlExecError::MalformedTrace(
                "streaming monitor requires a well-formed non-negative past horizon".to_owned(),
            ));
        }
        if !prog.event_guarded_adom() {
            return Err(SqlExecError::MalformedTrace(
                "streaming monitor requires EventGuardedAdom formula".to_owned(),
            ));
        }
        let engine = DuckDbEngine::new_in_memory(threads)?;
        let plan = plan_int_arith(prog.collapsed_formula(), prog.env(), None, None);
        Ok(Self {
            prog,
            past_horizon,
            engine,
            plan,
            tables_ready: false,
            retained: VecDeque::new(),
            adom_counts_i128: HashMap::new(),
            adom_counts_str: HashMap::new(),
            max_abs_ts_scaled: BigInt::zero(),
            max_abs_data: BigInt::zero(),
            last_ts: None,
            next_global_pos: 0,
        })
    }

    fn rebuild_retained_tables(&mut self, forced_tier: Option<SqlArithTier>) -> Result<(), SqlExecError> {
        let ts: Vec<ExactRat> = self.retained.iter().map(|(t, _, _)| t.clone()).collect();
        let snaps: Vec<IntSnapshot> = self.retained.iter().map(|(_, s, _)| s.clone()).collect();
        let base_idx = self.retained.front().map(|(_, _, p)| *p).unwrap_or(0);
        let trace = IntIndexedTrace::try_new(ts, snaps, base_idx)
            .ok_or_else(|| SqlExecError::MalformedTrace("retained window invalid".to_owned()))?;
        let new_plan = plan_int_arith(
            self.prog.collapsed_formula(),
            self.prog.env(),
            Some(&trace),
            forced_tier,
        );
        let is_exact = matches!(new_plan.tier(), SqlArithTier::ExactBigArith);
        let (data_ty, ts_ty) = if is_exact {
            ("VARCHAR", "VARCHAR")
        } else {
            ("HUGEINT", "HUGEINT")
        };
        create_base_schema(
            &self.engine.conn,
            data_ty,
            ts_ty,
            self.prog.rel_table(),
            self.prog.intervals(),
            is_exact,
        )?;
        self.adom_counts_i128.clear();
        self.adom_counts_str.clear();
        self.max_abs_ts_scaled = BigInt::zero();
        self.max_abs_data = BigInt::zero();
        self.plan = new_plan;
        self.tables_ready = true;

        let items: Vec<(ExactRat, IntSnapshot, usize)> = self.retained.iter().cloned().collect();
        self.append_items_to_duckdb(&items)?;
        if is_exact {
            let ts_vec: Vec<ExactRat> = self.retained.iter().map(|(t, _, _)| t.clone()).collect();
            load_clock_win_tables(&self.engine.conn, &ts_vec, base_idx, self.prog.intervals())?;
        }
        Ok(())
    }

    fn append_items_to_duckdb(&mut self, items: &[(ExactRat, IntSnapshot, usize)]) -> Result<(), SqlExecError> {
        let mut tick_app = self.engine.conn.appender("ticks").map_err(dberr)?;
        let mut fact_apps = Vec::with_capacity(self.prog.rel_table().entries().len());
        for (id, _) in self.prog.rel_table().entries().iter().enumerate() {
            let tname = RelSymbolTable::table_name(id);
            fact_apps.push(self.engine.conn.appender(&tname).map_err(dberr)?);
        }
        let mut new_adom_i128 = Vec::new();
        let mut new_adom_str = Vec::new();

        match &self.plan {
            IntArithPlan::ScaledHugeInt { s_ts, .. } => {
                let s_t = BigInt::from(*s_ts);
                for (ts, snap, gpos) in items {
                    let st = scale_rat_exact(ts, &s_t)
                        .and_then(|v| num_traits::ToPrimitive::to_i128(&v))
                        .ok_or_else(|| SqlExecError::DuckDb("scaled ts overflow".to_owned()))?;
                    tick_app
                        .append_row(params![*gpos as i64, st, *gpos as i128])
                        .map_err(dberr)?;
                    let abs_t = BigInt::from(st).abs();
                    if abs_t > self.max_abs_ts_scaled {
                        self.max_abs_ts_scaled = abs_t;
                    }
                    for (rel_name, tuples) in snap.relations() {
                        for tuple in tuples {
                            let mut ivals = Vec::with_capacity(tuple.len());
                            for val in tuple {
                                let iv = num_traits::ToPrimitive::to_i128(&val.to_bigint())
                                    .ok_or_else(|| SqlExecError::DuckDb("int overflow".to_owned()))?;
                                let abs_d = BigInt::from(iv).abs();
                                if abs_d > self.max_abs_data {
                                    self.max_abs_data = abs_d;
                                }
                                let entry = self.adom_counts_i128.entry(iv).or_insert(0);
                                if *entry == 0 {
                                    new_adom_i128.push(iv);
                                }
                                *entry += 1;
                                ivals.push(iv);
                            }
                            if let Some(id) = self.prog.rel_table().id_of(rel_name, tuple.len()) {
                                let mut vals = Vec::with_capacity(1 + tuple.len());
                                vals.push(Value::BigInt(*gpos as i64));
                                for iv in ivals {
                                    vals.push(Value::HugeInt(iv));
                                }
                                let refs: Vec<&dyn ToSql> = vals.iter().map(|v| v as &dyn ToSql).collect();
                                fact_apps[id].append_row(refs.as_slice()).map_err(dberr)?;
                            }
                        }
                    }
                }
            }
            IntArithPlan::ExactBigArith { .. } => {
                for (ts, snap, gpos) in items {
                    let ts_s = canonical_rat_str(ts);
                    tick_app
                        .append_row(params![*gpos as i64, ts_s, *gpos as i128])
                        .map_err(dberr)?;
                    for (rel_name, tuples) in snap.relations() {
                        for tuple in tuples {
                            let mut canon = Vec::with_capacity(tuple.len());
                            for val in tuple {
                                let cs = canonical_int_str(val);
                                let entry = self.adom_counts_str.entry(cs.clone()).or_insert(0);
                                if *entry == 0 {
                                    new_adom_str.push(cs.clone());
                                }
                                *entry += 1;
                                canon.push(cs);
                            }
                            if let Some(id) = self.prog.rel_table().id_of(rel_name, tuple.len()) {
                                let mut vals = Vec::with_capacity(1 + tuple.len());
                                vals.push(Value::BigInt(*gpos as i64));
                                for cs in canon {
                                    vals.push(Value::Text(cs));
                                }
                                let refs: Vec<&dyn ToSql> = vals.iter().map(|v| v as &dyn ToSql).collect();
                                fact_apps[id].append_row(refs.as_slice()).map_err(dberr)?;
                            }
                        }
                    }
                }
            }
        }
        tick_app.flush().map_err(dberr)?;
        for mut app in fact_apps {
            app.flush().map_err(dberr)?;
        }
        if !new_adom_i128.is_empty() || !new_adom_str.is_empty() {
            let mut adom_app = self.engine.conn.appender("adom").map_err(dberr)?;
            for v in new_adom_i128 {
                adom_app.append_row(params![v]).map_err(dberr)?;
            }
            for v in new_adom_str {
                adom_app.append_row(params![v]).map_err(dberr)?;
            }
            adom_app.flush().map_err(dberr)?;
        }
        Ok(())
    }

    fn batch_fits_current_plan(&self, batch: &[(ExactRat, IntSnapshot, usize)]) -> bool {
        let IntArithPlan::ScaledHugeInt { s_ts, .. } = &self.plan else {
            return true;
        };
        let s_t = BigInt::from(*s_ts);
        let mut max_t = self.max_abs_ts_scaled.clone();
        let mut max_d = self.max_abs_data.clone();
        for (ts, snap, _) in batch {
            let Some(st) = scale_rat_exact(ts, &s_t) else {
                return false;
            };
            max_t = max_t.max(st.abs());
            for (_, tuples) in snap.relations() {
                for tuple in tuples {
                    for val in tuple {
                        max_d = max_d.max(val.to_bigint().abs());
                    }
                }
            }
        }
        int_batch_fits_plan(self.prog.collapsed_formula(), &self.plan, &max_t, &max_d)
    }

    pub fn step_batch(&mut self, events: &[(ExactRat, IntSnapshot)]) -> Result<(Vec<bool>, u128), SqlExecError> {
        let t0 = Instant::now();
        if events.is_empty() {
            return Ok((Vec::new(), t0.elapsed().as_nanos()));
        }
        let mut prev = self.last_ts.clone();
        for (ts, _) in events {
            if !exact_rat_is_wf(ts) {
                return Err(SqlExecError::MalformedTrace(
                    "stream batch contains non-well-formed timestamp".to_owned(),
                ));
            }
            if let Some(ref p) = prev {
                if !p.le_rat(ts) {
                    return Err(SqlExecError::MalformedTrace(
                        "stream timestamps must be non-decreasing".to_owned(),
                    ));
                }
            }
            prev = Some(ts.clone());
        }

        let batch_start = self.next_global_pos;
        let batch_end = batch_start.checked_add(events.len()).ok_or_else(|| {
            SqlExecError::MalformedTrace("global event index overflow".to_owned())
        })?;
        let mut new_items = Vec::with_capacity(events.len());
        for (i, (ts, snap)) in events.iter().enumerate() {
            new_items.push((ts.clone(), snap.clone(), batch_start + i));
        }

        if self.prog.sep_tp() {
            let mut dom_set = HashSet::new();
            for (_, snap, _) in self.retained.iter().chain(new_items.iter()) {
                for (_, tuples) in snap.relations() {
                    for t in tuples {
                        for v in t {
                            dom_set.insert(canonical_int_str(v));
                        }
                    }
                }
            }
            for (_, _, gpos) in self.retained.iter().chain(new_items.iter()) {
                if !dom_set.contains(&gpos.to_string()) {
                    return Err(SqlExecError::TimesNotInDataDomain);
                }
            }
        }

        for item in &new_items {
            self.retained.push_back(item.clone());
        }
        self.next_global_pos = batch_end;
        self.last_ts = prev;

        if !self.tables_ready || !self.batch_fits_current_plan(&new_items) {
            self.rebuild_retained_tables(None)?;
        } else {
            self.append_items_to_duckdb(&new_items)?;
            if matches!(self.plan.tier(), SqlArithTier::ExactBigArith) {
                let base_idx = self.retained.front().map(|(_, _, p)| *p).unwrap_or(0);
                let ts_vec: Vec<ExactRat> = self.retained.iter().map(|(t, _, _)| t.clone()).collect();
                load_clock_win_tables(&self.engine.conn, &ts_vec, base_idx, self.prog.intervals())?;
            }
        }

        let trace_stats = if matches!(self.plan.tier(), SqlArithTier::ScaledHugeInt) {
            let mut mono = true;
            let mut prev_t: Option<&ExactRat> = None;
            for (t, _, _) in &self.retained {
                if let Some(pt) = prev_t {
                    if !pt.lt_rat(t) {
                        mono = false;
                        break;
                    }
                }
                prev_t = Some(t);
            }
            Some(OptTraceStats {
                strictly_mono_ts: mono,
                max_abs_data_scaled: self.max_abs_data.clone(),
                max_abs_ts_scaled: self.max_abs_ts_scaled.clone(),
            })
        } else {
            None
        };
        let (steps, root) =
            self.prog
                .render_steps(&self.plan, SqlPlanMode::Optimized, trace_stats.as_ref());
        let hits = exec_cte_steps(&self.engine.conn, &steps, &root, Some((batch_start, batch_end)))?;
        let mut verdicts = vec![false; events.len()];
        for h in hits {
            verdicts[h - batch_start] = true;
        }

        let cutoff_ts = self.last_ts.as_ref().unwrap().sub(&self.past_horizon);
        let mut evicted_snaps = Vec::new();
        while let Some((front_ts, _, _)) = self.retained.front() {
            if front_ts.lt_rat(&cutoff_ts) {
                let (_, snap, _) = self.retained.pop_front().unwrap();
                evicted_snaps.push(snap);
            } else {
                break;
            }
        }
        if !evicted_snaps.is_empty() {
            let new_min_pos = self.retained.front().map(|(_, _, p)| *p).unwrap_or(batch_end);
            self.engine
                .conn
                .execute_batch(&format!("DELETE FROM ticks WHERE pos < {new_min_pos};"))
                .map_err(dberr)?;
            for (id, _) in self.prog.rel_table().entries().iter().enumerate() {
                let tname = RelSymbolTable::table_name(id);
                self.engine
                    .conn
                    .execute_batch(&format!("DELETE FROM {tname} WHERE pos < {new_min_pos};"))
                    .map_err(dberr)?;
            }
            match &self.plan {
                IntArithPlan::ScaledHugeInt { .. } => {
                    let mut dead = Vec::new();
                    for snap in &evicted_snaps {
                        for (_, tuples) in snap.relations() {
                            for tuple in tuples {
                                for val in tuple {
                                    if let Some(iv) = num_traits::ToPrimitive::to_i128(&val.to_bigint()) {
                                        if let Some(cnt) = self.adom_counts_i128.get_mut(&iv) {
                                            *cnt -= 1;
                                            if *cnt == 0 {
                                                self.adom_counts_i128.remove(&iv);
                                                dead.push(iv);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    for dv in dead {
                        self.engine
                            .conn
                            .execute_batch(&format!("DELETE FROM adom WHERE val = CAST({dv} AS HUGEINT);"))
                            .map_err(dberr)?;
                    }
                }
                IntArithPlan::ExactBigArith { .. } => {
                    let mut dead = Vec::new();
                    for snap in &evicted_snaps {
                        for (_, tuples) in snap.relations() {
                            for tuple in tuples {
                                for val in tuple {
                                    let cs = canonical_int_str(val);
                                    if let Some(cnt) = self.adom_counts_str.get_mut(&cs) {
                                        *cnt -= 1;
                                        if *cnt == 0 {
                                            self.adom_counts_str.remove(&cs);
                                            dead.push(cs);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    for dv in dead {
                        self.engine
                            .conn
                            .execute_batch(&format!("DELETE FROM adom WHERE val = {};", sql_quote_str(&dv)))
                            .map_err(dberr)?;
                    }
                }
            }
        }

        Ok((verdicts, t0.elapsed().as_nanos()))
    }
}

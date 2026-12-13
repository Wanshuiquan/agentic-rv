# crv-core 规格编译覆盖清单

由 `./tools/lean-verus/run.sh write` 生成。各列为生成数 / 声明数。统计普通与受限公开的顶层函数及固有方法，包括 `verus!` 块。未展开其他宏，不计测试及隐式可见的 trait 实现。私有函数单独统计。

前三列只计有定义且非外部的 Verus 声明。exec 和 proof 生成签名与合约，保留原函数体。external 只读核对完整合约，函数体仍受信。uninterp 为无解释规格。Rust 列为 Verus 块外的函数。覆盖率不表示翻译已经证明保持语义。

| 模块 | spec | exec | proof | external | uninterp | Rust |
|---|---:|---:|---:|---:|---:|---:|
| ast_macros | 1/1 | 2/2 | 1/1 | — | — | 0/2 |
| compiler | 34/34 | 10/10 | 1/1 | — | — | 0/67 |
| formula | 3/3 | 11/11 | — | — | — | 0/34 |
| int_num | 6/6 | 29/29 | — | — | — | 0/10 |
| interval | 6/6 | 8/8 | 2/2 | — | — | — |
| iter_json | — | — | — | — | — | 0/23 |
| lia_compiler | 45/45 | 19/19 | 4/4 | — | — | 0/99 |
| lia_rqc | 10/10 | 8/8 | 10/10 | — | — | 0/16 |
| lia_rqc_philly | 44/44 | 15/15 | 8/8 | — | — | 0/1 |
| lib | — | — | — | — | — | — |
| locality | — | — | 6/6 | — | — | — |
| lra_rqc_philly | 73/73 | 18/18 | 6/6 | — | — | 0/1 |
| nra_compiler | 12/12 | 10/10 | — | 1/1 | — | 0/70 |
| nra_interval_filter | 11/11 | 12/12 | 8/8 | — | — | — |
| nra_rqc | 11/11 | 13/13 | 9/9 | 1/1 | — | 0/61 |
| num | 15/15 | 20/20 | 12/12 | — | — | 0/9 |
| online_classifier | — | — | — | — | — | 0/28 |
| rqc | 19/19 | 18/18 | 2/2 | — | — | 0/5 |
| trace | 15/15 | 14/14 | 3/3 | — | — | 0/9 |
| **总计** | 305/305 | 207/207 | 72/72 | 2/2 | — | 0/435 |

## 私有执行合约

另有 7 个显式登记的私有执行合约。这些函数必须保留私有可见性并接受 Verus 检查。

## 外部函数变动

以 `562408c` 的 45 个外部函数为基准，45 个同名实现已纳入 Verus 检查，新增 2 个外部函数。当前共 2 个，其中公开或受限公开 2 个，私有 0 个。外部类型规格另见 [TRUSTED.md](../../crv-rust/TRUSTED.md)。

| 状态 | 函数 |
|---|---|
| 转为检查实现 | `compiler::compile_lra` |
| 转为检查实现 | `compiler::eval_plan` |
| 转为检查实现 | `compiler::lra_query_is_wf` |
| 转为检查实现 | `compiler::try_eval_plan` |
| 转为检查实现 | `int_num::ExactInt::add` |
| 转为检查实现 | `int_num::ExactInt::clone_int` |
| 转为检查实现 | `int_num::ExactInt::div_rem_euclid_pos` |
| 转为检查实现 | `int_num::ExactInt::mul` |
| 转为检查实现 | `int_num::ExactInt::neg` |
| 转为检查实现 | `int_num::ExactInt::sub` |
| 转为检查实现 | `lia_compiler::clone_int_snapshot` |
| 转为检查实现 | `lia_compiler::compile_lia` |
| 转为检查实现 | `lia_compiler::eval_lia_plan` |
| 转为检查实现 | `lia_compiler::lia_query_is_wf` |
| 转为检查实现 | `lia_compiler::try_eval_lia_plan` |
| 转为检查实现 | `lia_rqc::sort_and_dedup_ints` |
| 转为检查实现 | `lia_rqc_philly::compile_lia_philly_rqc` |
| 转为检查实现 | `lia_rqc_philly::has_no_bound_ex_z_tp` |
| 转为检查实现 | `lia_rqc_philly::is_linear_in_ex_z` |
| 转为检查实现 | `lia_rqc_philly::is_no_ex_z` |
| 转为检查实现 | `lia_rqc_philly::rqc_collapse_lia_philly` |
| 转为检查实现 | `lia_rqc_philly::try_eval_lia_philly_plan` |
| 转为检查实现 | `lra_rqc_philly::compile_lra_philly_rqc` |
| 转为检查实现 | `lra_rqc_philly::has_linear_ex_r_targets` |
| 转为检查实现 | `lra_rqc_philly::has_no_bound_real_lra_tp` |
| 转为检查实现 | `lra_rqc_philly::rqc_collapse_lra_philly` |
| 转为检查实现 | `lra_rqc_philly::try_eval_lra_philly_plan` |
| 转为检查实现 | `nra_compiler::compile_nra` |
| 转为检查实现 | `nra_compiler::eval_nra_plan` |
| 转为检查实现 | `nra_compiler::nra_query_is_wf` |
| 转为检查实现 | `nra_interval_filter::filter_bool_nra_software` |
| 转为检查实现 | `nra_interval_filter::tail_sign_at_inf` |
| 转为检查实现 | `nra_rqc::nra_decide_1` |
| 转为检查实现 | `num::ExactRat::add` |
| 转为检查实现 | `num::ExactRat::clone_rat` |
| 转为检查实现 | `num::ExactRat::div_checked` |
| 转为检查实现 | `num::ExactRat::eq_rat` |
| 转为检查实现 | `num::ExactRat::le_rat` |
| 转为检查实现 | `num::ExactRat::lt_rat` |
| 转为检查实现 | `num::ExactRat::mul` |
| 转为检查实现 | `num::ExactRat::neg` |
| 转为检查实现 | `num::ExactRat::new` |
| 转为检查实现 | `num::ExactRat::sub` |
| 转为检查实现 | `rqc::sort_and_dedup_roots` |
| 转为检查实现 | `trace::clone_snapshot` |
| 新增外部 | `nra_compiler::eval_nra_real_projection` |
| 新增外部 | `nra_rqc::decide_sturm_residual` |

与 `c3886fd` 的 24 个外部函数相比，22 个同名实现已有生成合约并纳入检查，新增 2 个外部函数。
- `compiler::compile_lra`
- `compiler::eval_plan`
- `compiler::lra_query_is_wf`
- `compiler::try_eval_plan`
- `lia_compiler::compile_lia`
- `lia_compiler::eval_lia_plan`
- `lia_compiler::lia_query_is_wf`
- `lia_compiler::try_eval_lia_plan`
- `lia_rqc_philly::compile_lia_philly_rqc`
- `lia_rqc_philly::is_linear_in_ex_z`
- `lia_rqc_philly::rqc_collapse_lia_philly`
- `lia_rqc_philly::try_eval_lia_philly_plan`
- `lra_rqc_philly::compile_lra_philly_rqc`
- `lra_rqc_philly::has_linear_ex_r_targets`
- `lra_rqc_philly::rqc_collapse_lra_philly`
- `lra_rqc_philly::try_eval_lra_philly_plan`
- `nra_compiler::compile_nra`
- `nra_compiler::eval_nra_plan`
- `nra_compiler::nra_query_is_wf`
- `nra_interval_filter::filter_bool_nra_software`
- `nra_interval_filter::tail_sign_at_inf`
- `nra_rqc::nra_decide_1`

已删除的外部函数（不计入已验证实现）
- `int_num::native_from_digits`
- `num::native_ratio`

## 与 2fc1065 的对照

原有 31 个公开无解释规格均保留同名定义并接入生成器。原有 55 个公开外部函数中，55 个已转为由 Verus 检查实现的执行函数。删除、移出 Verus 或缺少生成来源的函数均不计入。下列数字按原始声明计算，新增规格与辅助函数不进入分子。

| 模块 | 已定义原无解释规格 | 原外部函数已验证 / 原总数 |
|---|---:|---:|
| compiler | 6 | 4/4 |
| int_num | 1 | 13/13 |
| lia_compiler | 5 | 4/4 |
| lia_rqc_philly | 7 | 6/6 |
| lra_rqc_philly | 2 | 6/6 |
| nra_compiler | 4 | 3/3 |
| nra_interval_filter | 1 | 2/2 |
| nra_rqc | 2 | 2/2 |
| num | 1 | 12/12 |
| trace | 2 | 3/3 |

## 直接来源

按生成器登记的主声明分组。原工程声明也可能使用专用翻译规则，模型可能另有定理连接原工程。下表包含登记的私有合约，不统计已证明语义等价的数量。

| 来源 | spec | exec | proof | external |
|---|---:|---:|---:|---:|
| Lean 库声明 | 8 | 3 | 3 | 0 |
| 原工程声明 | 119 | 71 | 10 | 1 |
| 工具内的 Lean 模型或定理 | 178 | 140 | 59 | 1 |

## 已生成的声明

全量未覆盖项见运行后生成的 `.tmp/lean-verus/inventory.jsonl`。

| Rust 声明 | 类别 | Lean 来源 | 编译入口 | 2fc1065 |
|---|---|---|---|---|
| `ast_macros::lemma_time_window_member_rat` | proof | `LeanVerus.Trace.temporalMember_rat` | [TraceWindows.lean](TraceWindows.lean) |  |
| `ast_macros::time_window_member` | spec | `LeanVerus.Trace.temporalMember` | [TraceWindows.lean](TraceWindows.lean) |  |
| `ast_macros::verified_future_window_range` | exec | `LeanVerus.Trace.temporalBand` | [TraceWindows.lean](TraceWindows.lean) |  |
| `ast_macros::verified_past_window_range` | exec | `LeanVerus.Trace.temporalBand` | [TraceWindows.lean](TraceWindows.lean) |  |
| `compiler::CTRAPlan::body` | exec | `CRV.CTRAPlan.body` | [Plans.lean](Plans.lean) |  |
| `compiler::CTRAPlan::body_spec` | spec | `CRV.CTRAPlan.body` | [Plans.lean](Plans.lean) |  |
| `compiler::CTRAPlan::future` | exec | `CRV.CTRAPlan.future` | [Plans.lean](Plans.lean) |  |
| `compiler::CTRAPlan::future_spec` | spec | `CRV.CTRAPlan.future` | [Plans.lean](Plans.lean) |  |
| `compiler::CTRAPlan::past` | exec | `CRV.CTRAPlan.past` | [Plans.lean](Plans.lean) |  |
| `compiler::CTRAPlan::past_spec` | spec | `CRV.CTRAPlan.past` | [Plans.lean](Plans.lean) |  |
| `compiler::CTRAPlan::wf` | spec | `LeanVerus.Plans.Plan.wf` | [Plans.lean](Plans.lean) |  |
| `compiler::build_lra_ctra` | exec | `LeanVerus.Plans.Plan.mk` | [Plans.lean](Plans.lean) |  |
| `compiler::compile_lra` | exec | `LeanVerus.RealEval.compiledPlan_semantics` | [RealEval.lean](RealEval.lean) | external |
| `compiler::core_formula_exact_env_spec` | spec | `LeanVerus.RealEnv.sourceNeed` | [RealEnv.lean](RealEnv.lean) |  |
| `compiler::core_formula_min_env_spec` | spec | `LeanVerus.RealEnv.sourceNeed` | [RealEnv.lean](RealEnv.lean) | uninterp |
| `compiler::core_lra_real_env` | spec | `Rat.cast` | [RealEval.lean](RealEval.lean) |  |
| `compiler::env_rat_wf` | spec | `LeanVerus.CoreRepresentation.envRatWf` | [Representation.lean](Representation.lean) |  |
| `compiler::eval_lra_formula_bounds` | spec | `CRV.CoreFormula.sat` | [RealEval.lean](RealEval.lean) |  |
| `compiler::eval_lra_spec` | spec | `CRV.CoreFormula.sat` | [RealEval.lean](RealEval.lean) | uninterp |
| `compiler::eval_plan` | exec | `CRV.evalPlan` | [RealEval.lean](RealEval.lean) | external |
| `compiler::eval_plan_spec` | spec | `CRV.evalPlan` | [RealEval.lean](RealEval.lean) | uninterp |
| `compiler::formula_past_only_spec` | spec | `CRV.CoreFormula.PastOnly` | [RealAst.lean](RealAst.lean) | uninterp |
| `compiler::lemma_lra_tree_rebase` | proof | `LeanVerus.RealEval.rebaseIndex` | [RealEval.lean](RealEval.lean) |  |
| `compiler::lra_affine_eval_tree` | spec | `CRV.QueryPlan` | [RealAst.lean](RealAst.lean) |  |
| `compiler::lra_eval_active_domain` | spec | `CRV.IndexedTrace.mem_dataDomain` | [RealEval.lean](RealEval.lean) |  |
| `compiler::lra_eval_in_range` | spec | `CRV.CoreFormula.sat` | [RealEval.lean](RealEval.lean) |  |
| `compiler::lra_eval_tree` | spec | `CRV.CoreFormula.sat` | [RealEval.lean](RealEval.lean) |  |
| `compiler::lra_eval_tree_need` | spec | `LeanVerus.RealEnv.Tree.need` | [RealEnv.lean](RealEnv.lean) |  |
| `compiler::lra_eval_tree_wf` | spec | `LeanVerus.RealEnv.Tree.wf` | [RealEnv.lean](RealEnv.lean) |  |
| `compiler::lra_formula_eval_tree` | spec | `CRV.CoreFormula` | [RealEval.lean](RealEval.lean) |  |
| `compiler::lra_matrix_need` | spec | `LeanVerus.RealEnv.Matrix.need` | [RealEnv.lean](RealEnv.lean) |  |
| `compiler::lra_matrix_wf` | spec | `LeanVerus.RealEnv.Matrix.wf` | [RealEnv.lean](RealEnv.lean) |  |
| `compiler::lra_need_max` | spec | `Nat.max` | [RealEnv.lean](RealEnv.lean) |  |
| `compiler::lra_needs_max` | spec | `List.foldr` | [RealEnv.lean](RealEnv.lean) |  |
| `compiler::lra_past_only` | spec | `CRV.CoreFormula.PastOnly` | [RealAst.lean](RealAst.lean) |  |
| `compiler::lra_poly_need` | spec | `LeanVerus.RealEnv.Polynomial.need` | [RealEnv.lean](RealEnv.lean) |  |
| `compiler::lra_query_eval_tree` | spec | `CRV.ExecutableQuery` | [RealAst.lean](RealAst.lean) |  |
| `compiler::lra_query_is_wf` | exec | `LeanVerus.RealEnv.queryWf` | [RealEnv.lean](RealEnv.lean) | external |
| `compiler::lra_query_min_env_spec` | spec | `LeanVerus.RealEnv.queryNeed` | [RealEnv.lean](RealEnv.lean) | uninterp |
| `compiler::lra_query_wf_spec` | spec | `LeanVerus.RealEnv.queryWf` | [RealEnv.lean](RealEnv.lean) | uninterp |
| `compiler::lra_real_cmp` | spec | `CRV.CmpOp.eval` | [RealExpr.lean](RealExpr.lean) |  |
| `compiler::lra_real_interval` | spec | `_private.RealExpr.0.LeanVerus.RealExpr.intervalShape` | [RealExpr.lean](RealExpr.lean) |  |
| `compiler::lra_real_matrix` | spec | `CRV.ParametricMatrix.instantiate` | [RealExpr.lean](RealExpr.lean) |  |
| `compiler::lra_real_poly_eval` | spec | `RV.Poly.eval` | [RealExpr.lean](RealExpr.lean) |  |
| `compiler::lra_rel_args_wf` | spec | `LeanVerus.RealEnv.relArgsWf` | [RealEnv.lean](RealEnv.lean) |  |
| `compiler::lra_source_guarded` | exec | `CRV.guardedAdomQ_iff` | [LraSeparation.lean](LraSeparation.lean) |  |
| `compiler::lra_source_is_wf` | exec | `CRV.wellFormedQ` | [LraViews.lean](LraViews.lean) |  |
| `compiler::lra_var_need` | spec | `LeanVerus.RealEnv.varNeed` | [RealEnv.lean](RealEnv.lean) |  |
| `compiler::try_eval_plan` | exec | `LeanVerus.RealEval.checkedResult_cases` | [RealEval.lean](RealEval.lean) | external |
| `formula::ArithAtom::all_rats_wf` | exec | `LeanVerus.LraViews.atomPartsWf` | [LraViews.lean](LraViews.lean) |  |
| `formula::ArithAtom::eval_rat_wf` | exec | `CRV.arithAtomEvalQ_iff` | [NraPlan.lean](NraPlan.lean) |  |
| `formula::ArithAtom::min_env_len_at_u128` | exec | `LeanVerus.NraPlan.atomDemand` | [NraPlan.lean](NraPlan.lean) |  |
| `formula::CoreFormula::horizon_wf` | exec | `CRV.horizon` | [LraStructure.lean](LraStructure.lean) |  |
| `formula::HorizonPair::is_finite_spec` | spec | `LeanVerus.CoreRepresentation.HorizonPair.isFinite` | [Representation.lean](Representation.lean) |  |
| `formula::HorizonPair::wf` | spec | `LeanVerus.CoreRepresentation.HorizonPair.wf` | [Representation.lean](Representation.lean) |  |
| `formula::Poly::all_rats_wf` | exec | `LeanVerus.LraViews.polyWf` | [LraViews.lean](LraViews.lean) |  |
| `formula::Poly::eval_rat_wf` | exec | `CRV.polyEvalQ_cast` | [NraPlan.lean](NraPlan.lean) |  |
| `formula::Poly::min_env_len_at_u128` | exec | `LeanVerus.RealEnv.Polynomial.need` | [NraPlan.lean](NraPlan.lean) |  |
| `formula::horizon_add` | exec | `CRV.Horizon.add` | [Horizon.lean](Horizon.lean) |  |
| `formula::horizon_max` | exec | `CRV.Horizon.max` | [Horizon.lean](Horizon.lean) |  |
| `formula::interval_upper_span` | exec | `CRV.upperSpan` | [Horizon.lean](Horizon.lean) |  |
| `formula::poly_eval_model` | spec | `CRV.polyEvalQ_cast` | [NraPlan.lean](NraPlan.lean) |  |
| `formula::var_req_at_depth` | exec | `LeanVerus.RealEnv.varNeed` | [NraPlan.lean](NraPlan.lean) |  |
| `int_num::BigIntVal::value_spec` | spec | `LeanVerus.Big.BigIntRep.valueSpec` | [Big.lean](Big.lean) |  |
| `int_num::ExactInt::abs_int` | exec | `LeanVerus.Numeric.int_abs` | [Numeric.lean](Numeric.lean) |  |
| `int_num::ExactInt::add` | exec | `LeanVerus.Numeric.int_add` | [Numeric.lean](Numeric.lean) | external |
| `int_num::ExactInt::clone_int` | exec | `LeanVerus.Big.cloneRep_view` | [Big.lean](Big.lean) | external |
| `int_num::ExactInt::compare_verified` | exec | `LeanVerus.Big.integerOrder` | [Big.lean](Big.lean) |  |
| `int_num::ExactInt::div_rem_euclid_pos` | exec | `LeanVerus.Numeric.int_euclid_ok_iff` | [Numeric.lean](Numeric.lean) | external |
| `int_num::ExactInt::eq_int` | exec | `LeanVerus.Numeric.int_eq` | [Numeric.lean](Numeric.lean) | external |
| `int_num::ExactInt::from_i128` | exec | `LeanVerus.Numeric.int_of_int` | [Numeric.lean](Numeric.lean) |  |
| `int_num::ExactInt::from_i64` | exec | `LeanVerus.Numeric.int_of_int` | [Numeric.lean](Numeric.lean) |  |
| `int_num::ExactInt::from_usize` | exec | `LeanVerus.Numeric.int_of_int` | [Numeric.lean](Numeric.lean) |  |
| `int_num::ExactInt::is_negative` | exec | `LeanVerus.Numeric.int_is_negative` | [Numeric.lean](Numeric.lean) | external |
| `int_num::ExactInt::is_positive` | exec | `LeanVerus.Numeric.int_is_positive` | [Numeric.lean](Numeric.lean) | external |
| `int_num::ExactInt::is_zero` | exec | `LeanVerus.Numeric.int_is_zero` | [Numeric.lean](Numeric.lean) | external |
| `int_num::ExactInt::le_int` | exec | `LeanVerus.Numeric.int_le` | [Numeric.lean](Numeric.lean) | external |
| `int_num::ExactInt::lt_int` | exec | `LeanVerus.Numeric.int_lt` | [Numeric.lean](Numeric.lean) | external |
| `int_num::ExactInt::mul` | exec | `LeanVerus.Numeric.int_mul` | [Numeric.lean](Numeric.lean) | external |
| `int_num::ExactInt::neg` | exec | `LeanVerus.Numeric.int_neg` | [Numeric.lean](Numeric.lean) | external |
| `int_num::ExactInt::one` | exec | `LeanVerus.Numeric.int_one` | [Numeric.lean](Numeric.lean) |  |
| `int_num::ExactInt::sub` | exec | `LeanVerus.Numeric.int_sub` | [Numeric.lean](Numeric.lean) | external |
| `int_num::ExactInt::to_signed_limbs` | exec | `LeanVerus.Big.fromInt` | [Big.lean](Big.lean) |  |
| `int_num::ExactInt::try_to_usize` | exec | `LeanVerus.Numeric.int_usize_reject_iff` | [Numeric.lean](Numeric.lean) | external |
| `int_num::ExactInt::view_int` | spec | `LeanVerus.CoreRepresentation.ExactInt.viewInt` | [Representation.lean](Representation.lean) |  |
| `int_num::ExactInt::zero` | exec | `LeanVerus.Numeric.int_zero` | [Numeric.lean](Numeric.lean) |  |
| `int_num::SignedLimbs::from_digits` | exec | `LeanVerus.Big.SignedLimbs.fromDigitsSpec` | [Big.lean](Big.lean) |  |
| `int_num::SignedLimbs::from_i128` | exec | `LeanVerus.Big.fromInt` | [Big.lean](Big.lean) |  |
| `int_num::SignedLimbs::is_negative` | exec | `LeanVerus.Big.SignedLimbs.isNegative` | [Big.lean](Big.lean) |  |
| `int_num::SignedLimbs::is_positive` | exec | `LeanVerus.Big.SignedLimbs.isPositive` | [Big.lean](Big.lean) |  |
| `int_num::SignedLimbs::is_zero` | exec | `LeanVerus.Big.SignedLimbs.isZero` | [Big.lean](Big.lean) |  |
| `int_num::SignedLimbs::to_exact_int` | exec | `LeanVerus.Big.fromInt` | [Big.lean](Big.lean) |  |
| `int_num::SignedLimbs::try_to_i128` | exec | `LeanVerus.Big.outsideBounds_iff` | [Big.lean](Big.lean) |  |
| `int_num::SignedLimbs::value` | spec | `LeanVerus.Big.SignedLimbs.value` | [Big.lean](Big.lean) |  |
| `int_num::big_int_view` | spec | `LeanVerus.Big.bigIntView` | [Big.lean](Big.lean) | uninterp |
| `int_num::compare_products` | exec | `LeanVerus.Big.productOrder` | [Big.lean](Big.lean) |  |
| `int_num::limb_magnitude` | spec | `LeanVerus.Big.limbMagnitude` | [Big.lean](Big.lean) |  |
| `int_num::signed_limb_value` | spec | `LeanVerus.Big.signedLimbValue` | [Big.lean](Big.lean) |  |
| `interval::Interval::clone_interval` | exec | `LeanVerus.Interval.cloneQ` | [Interval.lean](Interval.lean) |  |
| `interval::Interval::closed` | exec | `RV.Interval.closed` | [Interval.lean](Interval.lean) |  |
| `interval::Interval::closed_point` | exec | `RV.Interval.point` | [Interval.lean](Interval.lean) |  |
| `interval::Interval::contains` | exec | `CRV.containsQ` | [Frontend.lean](Frontend.lean) |  |
| `interval::Interval::contains_rat_spec` | spec | `CRV.containsQ` | [Frontend.lean](Frontend.lean) |  |
| `interval::Interval::is_well_formed` | exec | `LeanVerus.Interval.wellFormedQ` | [Interval.lean](Interval.lean) |  |
| `interval::Interval::lemma_lower_ok_mono` | proof | `_private.CrvBlock4.SinceQueue.0.CrvBlock4.lower_at_mono` | [Frontend.lean](Frontend.lean) |  |
| `interval::Interval::lemma_upper_ok_anti` | proof | `_private.CrvBlock4.SinceQueue.0.CrvBlock4.upper_at_anti` | [Frontend.lean](Frontend.lean) |  |
| `interval::Interval::lower_ok` | exec | `CRV.lowerOkQ` | [Frontend.lean](Frontend.lean) |  |
| `interval::Interval::lower_ok_spec` | spec | `CRV.lowerOkQ` | [Frontend.lean](Frontend.lean) |  |
| `interval::Interval::unbounded` | exec | `LeanVerus.Interval.unboundedQ` | [Interval.lean](Interval.lean) |  |
| `interval::Interval::upper_ok` | exec | `CRV.upperOkQ` | [Frontend.lean](Frontend.lean) |  |
| `interval::Interval::upper_ok_spec` | spec | `CRV.upperOkQ` | [Frontend.lean](Frontend.lean) |  |
| `interval::Interval::well_formed_spec` | spec | `LeanVerus.Interval.wellFormedQ` | [Interval.lean](Interval.lean) |  |
| `interval::Interval::wf` | spec | `LeanVerus.Frontend.Representation.Interval.wf` | [Frontend.lean](Frontend.lean) |  |
| `interval::RightBound::wf` | spec | `LeanVerus.Frontend.Representation.RightBound.wf` | [Frontend.lean](Frontend.lean) |  |
| `lia_compiler::IntIndexedTrace::base_idx` | exec | `LeanVerus.Trace.Storage.baseIdx` | [Trace.lean](Trace.lean) |  |
| `lia_compiler::IntIndexedTrace::base_idx_spec` | spec | `LeanVerus.Trace.Storage.baseIdx` | [Trace.lean](Trace.lean) |  |
| `lia_compiler::IntIndexedTrace::global_idx` | exec | `LeanVerus.Trace.Storage.globalIdx` | [Trace.lean](Trace.lean) |  |
| `lia_compiler::IntIndexedTrace::is_wf` | exec | `LeanVerus.Trace.Storage.wfInt` | [Trace.lean](Trace.lean) |  |
| `lia_compiler::IntIndexedTrace::len` | exec | `LeanVerus.Trace.Storage.len` | [Trace.lean](Trace.lean) |  |
| `lia_compiler::IntIndexedTrace::slice_trace` | exec | `LeanVerus.Trace.Storage.slicePost` | [TraceWindows.lean](TraceWindows.lean) |  |
| `lia_compiler::IntIndexedTrace::snapshots` | exec | `LeanVerus.Trace.Storage.snapshots` | [Trace.lean](Trace.lean) |  |
| `lia_compiler::IntIndexedTrace::snapshots_spec` | spec | `LeanVerus.Trace.Storage.snapshots` | [Trace.lean](Trace.lean) |  |
| `lia_compiler::IntIndexedTrace::try_new` | exec | `LeanVerus.Trace.Storage.tryNewPost` | [TraceWindows.lean](TraceWindows.lean) |  |
| `lia_compiler::IntIndexedTrace::ts` | exec | `LeanVerus.Trace.Storage.times` | [Trace.lean](Trace.lean) |  |
| `lia_compiler::IntIndexedTrace::ts_spec` | spec | `LeanVerus.Trace.Storage.times` | [Trace.lean](Trace.lean) |  |
| `lia_compiler::IntIndexedTrace::wf` | spec | `LeanVerus.Trace.Storage.wfInt` | [Trace.lean](Trace.lean) |  |
| `lia_compiler::IntIndexedTrace::wf_spec` | spec | `LeanVerus.Trace.Storage.wfInt` | [Trace.lean](Trace.lean) |  |
| `lia_compiler::IntSnapshot::relations` | exec | `LeanVerus.Presburger.SnapshotStorage.relations` | [Presburger.lean](Presburger.lean) |  |
| `lia_compiler::IntSnapshot::relations_spec` | spec | `LeanVerus.Presburger.SnapshotStorage.relations` | [Presburger.lean](Presburger.lean) |  |
| `lia_compiler::LiaCTRAPlan::body` | exec | `CRV.LiaCTRAPlan.body` | [Plans.lean](Plans.lean) |  |
| `lia_compiler::LiaCTRAPlan::body_spec` | spec | `CRV.LiaCTRAPlan.body` | [Plans.lean](Plans.lean) |  |
| `lia_compiler::LiaCTRAPlan::future` | exec | `CRV.LiaCTRAPlan.future` | [Plans.lean](Plans.lean) |  |
| `lia_compiler::LiaCTRAPlan::future_spec` | spec | `CRV.LiaCTRAPlan.future` | [Plans.lean](Plans.lean) |  |
| `lia_compiler::LiaCTRAPlan::past` | exec | `CRV.LiaCTRAPlan.past` | [Plans.lean](Plans.lean) |  |
| `lia_compiler::LiaCTRAPlan::past_spec` | spec | `CRV.LiaCTRAPlan.past` | [Plans.lean](Plans.lean) |  |
| `lia_compiler::LiaCTRAPlan::wf` | spec | `LeanVerus.Plans.Plan.wf` | [Plans.lean](Plans.lean) |  |
| `lia_compiler::ParametricLiaMatrix::is_wf` | exec | `LeanVerus.LiaAdmission.matrixAdmissionResult` | [LiaAdmission.lean](LiaAdmission.lean) |  |
| `lia_compiler::affine_axis` | private exec | `CRV.ConstIntAffineExpr.split_reconstruct` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::build_lia_ctra` | exec | `LeanVerus.Plans.Plan.mk` | [Plans.lean](Plans.lean) |  |
| `lia_compiler::clone_int_poly` | exec | `CRV.IntPoly` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::clone_int_snapshot` | private exec | `LeanVerus.Big.cloneRep_view` | [Big.lean](Big.lean) |  |
| `lia_compiler::compile_lia` | exec | `LeanVerus.Presburger.compileResult` | [PresburgerEval.lean](PresburgerEval.lean) | external |
| `lia_compiler::eval_lia_plan` | exec | `LeanVerus.Presburger.planEvalResult` | [PresburgerEval.lean](PresburgerEval.lean) | external |
| `lia_compiler::eval_lia_plan_spec` | spec | `LeanVerus.Presburger.planSat` | [PresburgerEval.lean](PresburgerEval.lean) | uninterp |
| `lia_compiler::eval_lia_spec` | spec | `CRV.IntFormula.sat` | [PresburgerEval.lean](PresburgerEval.lean) | uninterp |
| `lia_compiler::int_formula_min_env_spec` | spec | `LeanVerus.Presburger.formulaMinEnvLen` | [PresburgerEnv.lean](PresburgerEnv.lean) | uninterp |
| `lia_compiler::int_trace_len_spec` | spec | `LeanVerus.Trace.Storage.len` | [Trace.lean](Trace.lean) |  |
| `lia_compiler::int_trace_wf_spec` | spec | `LeanVerus.Trace.Storage.wfInt` | [Trace.lean](Trace.lean) |  |
| `lia_compiler::lemma_int_formula_rebase` | proof | `LeanVerus.Presburger.compiledBounds_rebase` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::lemma_int_trace_slice` | proof | `LeanVerus.Trace.Storage.slicePost_of_window` | [TraceWindows.lean](TraceWindows.lean) |  |
| `lia_compiler::lemma_lia_affine_query_rebase` | proof | `LeanVerus.Presburger.compiledBounds_rebase` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::lemma_lia_executable_query_rebase` | proof | `LeanVerus.Presburger.compiledBounds_rebase` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::lia_query_is_wf` | exec | `LeanVerus.LiaAdmission.admissionResult` | [LiaAdmission.lean](LiaAdmission.lean) | external |
| `lia_compiler::lia_query_min_env_spec` | spec | `LeanVerus.Presburger.executableMinEnvLen` | [PresburgerEnv.lean](PresburgerEnv.lean) | uninterp |
| `lia_compiler::lia_query_wf_spec` | spec | `LeanVerus.LiaAdmission.accepts` | [LiaAdmission.lean](LiaAdmission.lean) | uninterp |
| `lia_compiler::presburger_affine_env_len` | spec | `LeanVerus.Presburger.affineEnvLen` | [PresburgerEnv.lean](PresburgerEnv.lean) |  |
| `lia_compiler::presburger_atom_env_len` | spec | `LeanVerus.Presburger.atomEnvLen` | [PresburgerEnv.lean](PresburgerEnv.lean) |  |
| `lia_compiler::presburger_const_atom_env_len` | spec | `LeanVerus.Presburger.constAtomEnvLen` | [PresburgerEnv.lean](PresburgerEnv.lean) |  |
| `lia_compiler::presburger_env_at` | spec | `LeanVerus.Presburger.envAt` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_env_max` | spec | `Nat.max` | [PresburgerEnv.lean](PresburgerEnv.lean) |  |
| `lia_compiler::presburger_eval_affine` | spec | `CRV.ConstIntAffineExpr.eval` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_eval_affine_query` | spec | `CRV.LiaQueryPlan.sat` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_eval_atom` | spec | `CRV.IntArithAtom.eval` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_eval_const_atom` | spec | `CRV.ConstIntAtom.eval` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_eval_executable_query` | spec | `LeanVerus.Presburger.compiledSat` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_eval_formula` | spec | `CRV.IntFormula.sat` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_eval_param` | spec | `LeanVerus.Presburger.paramSat` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_eval_param_atom` | spec | `LeanVerus.Presburger.paramAtomSat` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_eval_poly` | spec | `CRV.IntPoly.eval` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_eval_slope` | spec | `CRV.evalParamSlope` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_exec_env_len` | spec | `LeanVerus.Presburger.executableEnvLen` | [PresburgerEnv.lean](PresburgerEnv.lean) |  |
| `lia_compiler::presburger_formula_env_len` | spec | `LeanVerus.Presburger.formulaEnvLen` | [PresburgerEnv.lean](PresburgerEnv.lean) |  |
| `lia_compiler::presburger_formula_rel_holds` | spec | `LeanVerus.Presburger.holdsRows` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_int_range` | spec | `LeanVerus.Presburger.compiledBounds_rebase` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_parametric_atom_env_len` | spec | `LeanVerus.Presburger.parametricAtomEnvLen` | [PresburgerEnv.lean](PresburgerEnv.lean) |  |
| `lia_compiler::presburger_parametric_env_len` | spec | `LeanVerus.Presburger.parametricEnvLen` | [PresburgerEnv.lean](PresburgerEnv.lean) |  |
| `lia_compiler::presburger_poly_env_len` | spec | `LeanVerus.Presburger.polyEnvLen` | [PresburgerEnv.lean](PresburgerEnv.lean) |  |
| `lia_compiler::presburger_query_env_len` | spec | `LeanVerus.Presburger.queryEnvLen` | [PresburgerEnv.lean](PresburgerEnv.lean) |  |
| `lia_compiler::presburger_query_rel_holds` | spec | `LeanVerus.Presburger.holdsRows` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_rows_for` | spec | `LeanVerus.Presburger.rowsFor` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_slope_env_len` | spec | `LeanVerus.Presburger.slopeEnvLen` | [PresburgerEnv.lean](PresburgerEnv.lean) |  |
| `lia_compiler::presburger_value_in_window` | spec | `LeanVerus.Presburger.valueInWindow` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::presburger_var_req` | spec | `LeanVerus.Presburger.varReq` | [PresburgerEnv.lean](PresburgerEnv.lean) |  |
| `lia_compiler::project_on_zero_slice` | private exec | `LeanVerus.Presburger.zeroSlice_sound` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::try_eval_lia_plan` | exec | `LeanVerus.Presburger.planTryEvalContract` | [PresburgerEval.lean](PresburgerEval.lean) | external |
| `lia_compiler::unit_has_unbounded_solution` | private exec | `LeanVerus.Presburger.unitTailAccepted_sound` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_compiler::unit_ray` | private exec | `LeanVerus.Presburger.unitTailUniform` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_rqc::LiaSplitBound::has_cut_spec` | spec | `CRV.LiaSplitBound.cutOf` | [LiaProofs.lean](LiaProofs.lean) |  |
| `lia_rqc::LiaSplitBound::holds_int_spec` | spec | `CRV.LiaSplitBound.holds` | [LiaArithmetic.lean](LiaArithmetic.lean) |  |
| `lia_rqc::build_lia_sample_points` | exec | `LeanVerus.LiaSamples.sample_contract` | [LiaSamples.lean](LiaSamples.lean) |  |
| `lia_rqc::ceil_div_pos` | exec | `CRV.ceilDivPos` | [LiaArithmetic.lean](LiaArithmetic.lean) |  |
| `lia_rqc::cmp_eval_int` | exec | `CRV.CmpOp.eval` | [Frontend.lean](Frontend.lean) |  |
| `lia_rqc::cmp_eval_int_spec` | spec | `CRV.CmpOp.eval` | [Frontend.lean](Frontend.lean) |  |
| `lia_rqc::contains_int_elem` | spec | `LeanVerus.LiaHelly.containsInt` | [LiaHellyContracts.lean](LiaHellyContracts.lean) |  |
| `lia_rqc::floor_div_pos` | exec | `CRV.floorDivPos` | [LiaArithmetic.lean](LiaArithmetic.lean) |  |
| `lia_rqc::lemma_ceil_div_pos_iff` | proof | `LeanVerus.LiaArithmetic.lemma_ceil_div_pos_iff` | [LiaArithmetic.lean](LiaArithmetic.lean) |  |
| `lia_rqc::lemma_cmp_neg_flip` | proof | `LeanVerus.LiaArithmetic.lemma_cmp_neg_flip` | [LiaArithmetic.lean](LiaArithmetic.lean) |  |
| `lia_rqc::lemma_exists_above_all` | proof | `LeanVerus.LiaProofs.lemma_exists_above_all` | [LiaProofs.lean](LiaProofs.lean) |  |
| `lia_rqc::lemma_exists_below_all` | proof | `LeanVerus.LiaProofs.lemma_exists_below_all` | [LiaProofs.lean](LiaProofs.lean) |  |
| `lia_rqc::lemma_floor_div_pos_iff` | proof | `LeanVerus.LiaArithmetic.lemma_floor_div_pos_iff` | [LiaArithmetic.lean](LiaArithmetic.lean) |  |
| `lia_rqc::lemma_int_interval_pigeonhole` | proof | `LeanVerus.LiaProofs.lemma_int_interval_pigeonhole` | [LiaProofs.lean](LiaProofs.lean) |  |
| `lia_rqc::lemma_pos_mul_eq_iff` | proof | `LeanVerus.LiaArithmetic.lemma_pos_mul_eq_iff` | [LiaArithmetic.lean](LiaArithmetic.lean) |  |
| `lia_rqc::lemma_seq_max_int_spec` | proof | `LeanVerus.LiaProofs.lemma_seq_max_int_spec` | [LiaProofs.lean](LiaProofs.lean) |  |
| `lia_rqc::lemma_seq_min_int_spec` | proof | `LeanVerus.LiaProofs.lemma_seq_min_int_spec` | [LiaProofs.lean](LiaProofs.lean) |  |
| `lia_rqc::lemma_seq_pigeonhole` | proof | `LeanVerus.LiaProofs.lemma_seq_pigeonhole` | [LiaProofs.lean](LiaProofs.lean) |  |
| `lia_rqc::lia_cut_has_sample` | spec | `CRV.exists_buildLiaSamples_witness` | [LiaSamples.lean](LiaSamples.lean) |  |
| `lia_rqc::lia_helly_decide` | exec | `CRV.liaHellyDecide_iff_exists` | [LiaHellyContracts.lean](LiaHellyContracts.lean) |  |
| `lia_rqc::lia_helly_decide_with_probe` | exec | `LeanVerus.LiaHelly.probeCondition_iff` | [LiaHellyContracts.lean](LiaHellyContracts.lean) |  |
| `lia_rqc::lia_helly_spec` | spec | `CRV.liaHellyDecide_iff_exists` | [LiaHellyContracts.lean](LiaHellyContracts.lean) |  |
| `lia_rqc::lia_same_cut_order` | spec | `CRV.SameIntCutOrder` | [LiaSamples.lean](LiaSamples.lean) |  |
| `lia_rqc::lia_sign_split_bound` | exec | `CRV.liaSignSplit_sound` | [LiaArithmetic.lean](LiaArithmetic.lean) |  |
| `lia_rqc::seq_max_int` | spec | `LeanVerus.LiaProofs.seq_max_int` | [LiaProofs.lean](LiaProofs.lean) |  |
| `lia_rqc::seq_min_int` | spec | `LeanVerus.LiaProofs.seq_min_int` | [LiaProofs.lean](LiaProofs.lean) |  |
| `lia_rqc::sort_and_dedup_ints` | exec | `LeanVerus.SortDedup.sortFacts` | [SortDedup.lean](SortDedup.lean) |  |
| `lia_rqc::strictly_increasing_int_spec` | spec | `CRV.buildLiaSamples_strictMono` | [LiaSamples.lean](LiaSamples.lean) |  |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::body` | exec | `LeanVerus.Plans.Collapsed.body` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::body_spec` | spec | `LeanVerus.Plans.Collapsed.body` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::future` | exec | `LeanVerus.Plans.Collapsed.future` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::future_spec` | spec | `LeanVerus.Plans.Collapsed.future` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::min_env_len` | exec | `LeanVerus.Plans.Collapsed.minEnvLen` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::min_env_len_spec` | spec | `LeanVerus.Plans.Collapsed.minEnvLen` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::past` | exec | `LeanVerus.Plans.Collapsed.past` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::past_spec` | spec | `LeanVerus.Plans.Collapsed.past` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::plan` | exec | `LeanVerus.Plans.Collapsed.plan` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::plan_spec` | spec | `LeanVerus.Plans.Collapsed.plan` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::requires_times_in_data_domain` | exec | `LeanVerus.Plans.Collapsed.needsTimesInDomain` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::requires_times_in_data_domain_spec` | spec | `LeanVerus.Plans.Collapsed.needsTimesInDomain` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::sep_tp` | exec | `LeanVerus.Plans.Collapsed.sepTp` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::sep_tp_spec` | spec | `LeanVerus.Plans.Collapsed.sepTp` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::wf` | spec | `LeanVerus.Plans.Collapsed.wfLia` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::check_lia_source` | exec | `CRV.compileLIA` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_rqc_philly::checked_lcm_u128_spec` | spec | `LeanVerus.LiaPhilly.least_multiple` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |  |
| `lia_rqc_philly::compile_lia_leaf` | exec | `CRV.compileLIA` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `lia_rqc_philly::compile_lia_philly_rqc` | exec | `CRV.compileLiaPhillyRqcWith` | [LiaStructure.lean](LiaStructure.lean) | external |
| `lia_rqc_philly::has_no_bound_ex_z_tp` | exec | `CRV.IntFormula.NoBoundExZTp` | [LiaStructure.lean](LiaStructure.lean) | external |
| `lia_rqc_philly::has_no_bound_ex_z_tp_spec` | spec | `CRV.IntFormula.NoBoundExZTp` | [LiaStructure.lean](LiaStructure.lean) |  |
| `lia_rqc_philly::int_event_times_in_snapshot_spec` | spec | `LeanVerus.Trace.Storage.eventTimes` | [TraceMembership.lean](TraceMembership.lean) |  |
| `lia_rqc_philly::int_formula_binder_view` | spec | `LeanVerus.Presburger.binderView` | [Presburger.lean](Presburger.lean) | uninterp |
| `lia_rqc_philly::int_formula_guarded_adom_spec` | spec | `CRV.IntFormula.guardedAdomQ` | [Presburger.lean](Presburger.lean) | uninterp |
| `lia_rqc_philly::int_formula_horizon_spec` | spec | `LeanVerus.Presburger.checkedHorizon` | [Presburger.lean](Presburger.lean) | uninterp |
| `lia_rqc_philly::int_formula_intervals_wf_spec` | spec | `CRV.IntFormula.wellFormedQ` | [Presburger.lean](Presburger.lean) | uninterp |
| `lia_rqc_philly::int_formula_moduli_valid_spec` | spec | `LeanVerus.Presburger.moduliValid` | [Presburger.lean](Presburger.lean) | uninterp |
| `lia_rqc_philly::int_poly_is_constant` | spec | `CRV.intPolyConstant` | [LiaStructure.lean](LiaStructure.lean) |  |
| `lia_rqc_philly::int_poly_linear_in` | spec | `CRV.IntPoly.LinearIn` | [LiaStructure.lean](LiaStructure.lean) |  |
| `lia_rqc_philly::int_poly_no_var_in` | spec | `CRV.IntPoly.NoVarIn` | [LiaStructure.lean](LiaStructure.lean) |  |
| `lia_rqc_philly::int_snapshot_contains_spec` | spec | `LeanVerus.Presburger.snapshotContains` | [Presburger.lean](Presburger.lean) | uninterp |
| `lia_rqc_philly::int_times_in_data_domain_spec` | spec | `LeanVerus.Trace.Storage.timesInDataDomain` | [TraceMembership.lean](TraceMembership.lean) |  |
| `lia_rqc_philly::int_trace_active_domain_contains_spec` | spec | `LeanVerus.Trace.Storage.containsAny` | [TraceMembership.lean](TraceMembership.lean) |  |
| `lia_rqc_philly::is_ex_z_index` | spec | `LeanVerus.LiaStructure.maskLookup` | [LiaStructure.lean](LiaStructure.lean) |  |
| `lia_rqc_philly::is_linear_in_ex_z` | exec | `CRV.IntFormula.LinearInExZ` | [LiaStructure.lean](LiaStructure.lean) | external |
| `lia_rqc_philly::is_linear_in_ex_z_spec` | spec | `CRV.IntFormula.LinearInExZ` | [LiaStructure.lean](LiaStructure.lean) |  |
| `lia_rqc_philly::is_no_ex_z` | exec | `CRV.IntFormula.NoExZ` | [LiaStructure.lean](LiaStructure.lean) | external |
| `lia_rqc_philly::is_no_ex_z_spec` | spec | `CRV.IntFormula.NoExZ` | [LiaStructure.lean](LiaStructure.lean) |  |
| `lia_rqc_philly::lemma_int_event_times_in_snapshot_implies_times_in_data_domain` | proof | `LeanVerus.Trace.Storage.eventTimes_implies` | [TraceMembership.lean](TraceMembership.lean) |  |
| `lia_rqc_philly::lemma_int_event_times_in_snapshot_slice` | proof | `LeanVerus.Trace.Storage.eventTimes_slice` | [TraceMembership.lean](TraceMembership.lean) |  |
| `lia_rqc_philly::lemma_period_multiple_mod_invariant` | proof | `LeanVerus.LiaPhilly.lemma_period_multiple_mod_invariant` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |  |
| `lia_rqc_philly::lemma_scaled_cmp_neg` | proof | `LeanVerus.LiaPhilly.lemma_scaled_cmp_neg` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |  |
| `lia_rqc_philly::lemma_scaled_cmp_pos` | proof | `LeanVerus.LiaPhilly.lemma_scaled_cmp_pos` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |  |
| `lia_rqc_philly::lemma_scaled_cmp_unit_reconstruct` | proof | `LeanVerus.LiaPhilly.lemma_scaled_cmp_unit_reconstruct` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |  |
| `lia_rqc_philly::lemma_scaled_congr_unit_reconstruct` | proof | `LeanVerus.LiaPhilly.lemma_scaled_congr_unit_reconstruct` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |  |
| `lia_rqc_philly::lemma_unit_cut_order_invariant` | proof | `LeanVerus.LiaPhilly.lemma_unit_cut_order_invariant` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |  |
| `lia_rqc_philly::lia_affine_query_view` | spec | `LeanVerus.Presburger.affineQueryView` | [Presburger.lean](Presburger.lean) | uninterp |
| `lia_rqc_philly::lia_philly_plan_wf_spec` | spec | `LeanVerus.Plans.Collapsed.wfLia` | [Plans.lean](Plans.lean) |  |
| `lia_rqc_philly::lia_query_no_project_spec` | spec | `LeanVerus.LiaStructure.affineNoProject` | [LiaStructure.lean](LiaStructure.lean) |  |
| `lia_rqc_philly::lia_query_project_free` | spec | `CRV.LiaQueryPlan.NoProject` | [LiaStructure.lean](LiaStructure.lean) |  |
| `lia_rqc_philly::linear_in_ex_z_view` | spec | `CRV.IntFormula.LinearInExZAux` | [LiaStructure.lean](LiaStructure.lean) |  |
| `lia_rqc_philly::no_bound_ex_z_tp_view` | spec | `CRV.IntFormula.NoBoundExZTpAux` | [LiaStructure.lean](LiaStructure.lean) |  |
| `lia_rqc_philly::no_ex_z_view` | spec | `CRV.IntFormula.NoExZ` | [LiaStructure.lean](LiaStructure.lean) |  |
| `lia_rqc_philly::period_within_budget_spec` | spec | `LeanVerus.LiaPhilly.period_within_budget` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |  |
| `lia_rqc_philly::positive_common_multiple` | spec | `LeanVerus.LiaPhilly.positive_common_multiple` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |  |
| `lia_rqc_philly::presburger_atom_binder_view` | spec | `LeanVerus.Presburger.atomView` | [Presburger.lean](Presburger.lean) |  |
| `lia_rqc_philly::presburger_atom_moduli_valid` | spec | `LeanVerus.Presburger.atomModuliValid` | [Presburger.lean](Presburger.lean) |  |
| `lia_rqc_philly::presburger_horizon` | spec | `CRV.IntFormula.horizon` | [Presburger.lean](Presburger.lean) |  |
| `lia_rqc_philly::presburger_horizon_add` | spec | `LeanVerus.Presburger.pairHorizonAdd` | [Presburger.lean](Presburger.lean) |  |
| `lia_rqc_philly::presburger_horizon_max` | spec | `LeanVerus.Presburger.pairHorizonMax` | [Presburger.lean](Presburger.lean) |  |
| `lia_rqc_philly::presburger_int_binds_at` | spec | `CRV.IntFormula.intBindsWhere` | [Presburger.lean](Presburger.lean) |  |
| `lia_rqc_philly::presburger_poly_binder_view` | spec | `LeanVerus.Presburger.polyView` | [Presburger.lean](Presburger.lean) |  |
| `lia_rqc_philly::presburger_query_project_view` | spec | `LeanVerus.Presburger.projectView` | [Presburger.lean](Presburger.lean) |  |
| `lia_rqc_philly::presburger_upper_span` | spec | `CRV.upperSpan` | [Presburger.lean](Presburger.lean) |  |
| `lia_rqc_philly::rqc_collapse_lia_philly` | exec | `CRV.rqcCollapseLiaPhillyWith` | [LiaStructure.lean](LiaStructure.lean) | external |
| `lia_rqc_philly::scaled_cmp_flip_spec` | spec | `LeanVerus.LiaPhilly.scaled_cmp_flip_spec` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |  |
| `lia_rqc_philly::try_eval_lia_philly_plan` | exec | `LeanVerus.LiaStructure.phillyEvalResult` | [LiaStructure.lean](LiaStructure.lean) | external |
| `locality::lemma_core_formula_window_local` | proof | `CRV.horizon_locality` | [NraPlan.lean](NraPlan.lean) |  |
| `locality::lemma_core_horizon` | proof | `CRV.horizon` | [NraPlan.lean](NraPlan.lean) |  |
| `locality::lemma_int_formula_window_local` | proof | `CRV.IntFormula.int_horizon_locality` | [PresburgerEval.lean](PresburgerEval.lean) |  |
| `locality::lemma_real_fraction_order` | proof | `_private.NraPlan.0.LeanVerus.NraPlan.rational_order_model` | [NraPlan.lean](NraPlan.lean) |  |
| `locality::lemma_time_shift` | proof | `_private.NraPlan.0.LeanVerus.NraPlan.rational_shift_model` | [NraPlan.lean](NraPlan.lean) |  |
| `locality::lemma_window_exists` | proof | `LeanVerus.Trace.planWindow` | [TraceWindows.lean](TraceWindows.lean) |  |
| `lra_rqc_philly::LraPhillyCollapsedPlan::body` | exec | `LeanVerus.Plans.Collapsed.body` | [Plans.lean](Plans.lean) |  |
| `lra_rqc_philly::LraPhillyCollapsedPlan::body_spec` | spec | `LeanVerus.Plans.Collapsed.body` | [Plans.lean](Plans.lean) |  |
| `lra_rqc_philly::LraPhillyCollapsedPlan::future` | exec | `LeanVerus.Plans.Collapsed.future` | [Plans.lean](Plans.lean) |  |
| `lra_rqc_philly::LraPhillyCollapsedPlan::future_spec` | spec | `LeanVerus.Plans.Collapsed.future` | [Plans.lean](Plans.lean) |  |
| `lra_rqc_philly::LraPhillyCollapsedPlan::min_env_len` | exec | `LeanVerus.Plans.Collapsed.minEnvLen` | [Plans.lean](Plans.lean) |  |
| `lra_rqc_philly::LraPhillyCollapsedPlan::min_env_len_spec` | spec | `LeanVerus.Plans.Collapsed.minEnvLen` | [Plans.lean](Plans.lean) |  |
| `lra_rqc_philly::LraPhillyCollapsedPlan::past` | exec | `LeanVerus.Plans.Collapsed.past` | [Plans.lean](Plans.lean) |  |
| `lra_rqc_philly::LraPhillyCollapsedPlan::past_spec` | spec | `LeanVerus.Plans.Collapsed.past` | [Plans.lean](Plans.lean) |  |
| `lra_rqc_philly::LraPhillyCollapsedPlan::plan` | exec | `LeanVerus.Plans.Collapsed.plan` | [Plans.lean](Plans.lean) |  |
| `lra_rqc_philly::LraPhillyCollapsedPlan::plan_spec` | spec | `LeanVerus.Plans.Collapsed.plan` | [Plans.lean](Plans.lean) |  |
| `lra_rqc_philly::LraPhillyCollapsedPlan::requires_times_in_data_domain` | exec | `LeanVerus.Plans.Collapsed.needsTimesInDomain` | [Plans.lean](Plans.lean) |  |
| `lra_rqc_philly::LraPhillyCollapsedPlan::requires_times_in_data_domain_spec` | spec | `LeanVerus.Plans.Collapsed.needsTimesInDomain` | [Plans.lean](Plans.lean) |  |
| `lra_rqc_philly::LraPhillyCollapsedPlan::sep_tp` | exec | `LeanVerus.Plans.Collapsed.sepTp` | [Plans.lean](Plans.lean) |  |
| `lra_rqc_philly::LraPhillyCollapsedPlan::sep_tp_spec` | spec | `LeanVerus.Plans.Collapsed.sepTp` | [Plans.lean](Plans.lean) |  |
| `lra_rqc_philly::compile_lra_leaf` | exec | `CRV.compileBody_sound` | [LraAffine.lean](LraAffine.lean) |  |
| `lra_rqc_philly::compile_lra_philly_rqc` | exec | `CRV.compileLraPhillyRqc` | [LraRuntime.lean](LraRuntime.lean) | external |
| `lra_rqc_philly::core_formula_all_wf_spec` | spec | `CRV.wellFormedQ` | [LraViews.lean](LraViews.lean) |  |
| `lra_rqc_philly::core_formula_bounded_horizon_spec` | spec | `LeanVerus.LraViews.boundedHorizon` | [LraViews.lean](LraViews.lean) |  |
| `lra_rqc_philly::core_formula_guarded_adom_spec` | spec | `CRV.guardedAdomQ_iff` | [LraSeparation.lean](LraSeparation.lean) |  |
| `lra_rqc_philly::eval_after_cmp` | exec | `CRV.lraVSubstAfterAtom` | [Finite.lean](Finite.lean) |  |
| `lra_rqc_philly::eval_exact_cmp` | exec | `CRV.mkArithAtom` | [Finite.lean](Finite.lean) |  |
| `lra_rqc_philly::eval_lra_philly_plan_spec` | spec | `LeanVerus.LraRuntime.evalProjection` | [LraRuntime.lean](LraRuntime.lean) |  |
| `lra_rqc_philly::eval_neg_inf_cmp` | exec | `CRV.lraVSubstNegInfAtom` | [Finite.lean](Finite.lean) |  |
| `lra_rqc_philly::has_linear_ex_r_targets` | exec | `CRV.hasLinearExRTargets` | [LraAffine.lean](LraAffine.lean) | external |
| `lra_rqc_philly::has_linear_ex_r_targets_spec` | spec | `CRV.hasLinearExRTargets` | [LraAffine.lean](LraAffine.lean) |  |
| `lra_rqc_philly::has_no_bound_real_lra_tp` | exec | `CRV.noBoundRealLraTp` | [LraViews.lean](LraViews.lean) | external |
| `lra_rqc_philly::has_no_bound_real_lra_tp_spec` | spec | `CRV.noBoundRealLraTp` | [LraViews.lean](LraViews.lean) |  |
| `lra_rqc_philly::is_no_ex_r` | exec | `CRV.lraNoExR` | [RealAst.lean](RealAst.lean) | external |
| `lra_rqc_philly::is_no_ex_r_spec` | spec | `CRV.lraNoExR` | [LraViews.lean](LraViews.lean) |  |
| `lra_rqc_philly::lemma_event_times_in_snapshot_implies_times_in_data_domain` | proof | `LeanVerus.Trace.Storage.eventTimes_implies` | [TraceMembership.lean](TraceMembership.lean) |  |
| `lra_rqc_philly::lemma_event_times_in_snapshot_slice` | proof | `LeanVerus.Trace.Storage.eventTimes_slice_and_domain` | [TraceMembership.lean](TraceMembership.lean) |  |
| `lra_rqc_philly::lemma_lra_collapse_no_ex_r` | proof | `CRV.rqcCollapseLraPhilly_noExR` | [LraStructure.lean](LraStructure.lean) |  |
| `lra_rqc_philly::lemma_lra_virtual_after_sound` | proof | `LeanVerus.Finite.lraAfter_sound` | [Finite.lean](Finite.lean) |  |
| `lra_rqc_philly::lemma_lra_virtual_exact_sound` | proof | `LeanVerus.Finite.lraExact_sound` | [Finite.lean](Finite.lean) |  |
| `lra_rqc_philly::lemma_lra_virtual_neg_inf_sound` | proof | `LeanVerus.Finite.lraNegInf_sound` | [Finite.lean](Finite.lean) |  |
| `lra_rqc_philly::lra_affine_binary` | spec | `Option.bind` | [RealExpr.lean](RealExpr.lean) |  |
| `lra_rqc_philly::lra_affine_poly_view` | spec | `CRV.ConstAffineExpr` | [RealExpr.lean](RealExpr.lean) |  |
| `lra_rqc_philly::lra_affine_query_view` | spec | `CRV.ExecutableQuery` | [RealAst.lean](RealAst.lean) | uninterp |
| `lra_rqc_philly::lra_affine_unary` | spec | `Option.map` | [RealExpr.lean](RealExpr.lean) |  |
| `lra_rqc_philly::lra_affine_var` | spec | `CRV.ConstAffineExpr.var` | [RealExpr.lean](RealExpr.lean) |  |
| `lra_rqc_philly::lra_arity_fits` | exec | `LeanVerus.RealEnv.queryNeed` | [RealEnv.lean](RealEnv.lean) |  |
| `lra_rqc_philly::lra_bind_active_slots` | spec | `CRV.lraBindActiveSlots` | [LraCandidates.lean](LraCandidates.lean) |  |
| `lra_rqc_philly::lra_binds_where` | spec | `CRV.bindsWhere` | [LraSeparation.lean](LraSeparation.lean) |  |
| `lra_rqc_philly::lra_collapse_formula` | spec | `CRV.rqcCollapseLraPhilly` | [LraStructure.lean](LraStructure.lean) |  |
| `lra_rqc_philly::lra_collapse_indices_fit` | spec | `LeanVerus.LraCollapseIndices.collapseIndicesFit` | [LraCollapseIndices.lean](LraCollapseIndices.lean) |  |
| `lra_rqc_philly::lra_collapse_sound_spec` | spec | `LeanVerus.LraRuntime.collapseSound` | [LraRuntime.lean](LraRuntime.lean) |  |
| `lra_rqc_philly::lra_collect_templates` | spec | `CRV.collectLraTemplates` | [LraTemplates.lean](LraTemplates.lean) |  |
| `lra_rqc_philly::lra_compile_affine` | spec | `CRV.compileAffineExpr` | [LraAffine.lean](LraAffine.lean) |  |
| `lra_rqc_philly::lra_compile_body` | spec | `CRV.compileBody` | [LraAffine.lean](LraAffine.lean) |  |
| `lra_rqc_philly::lra_conj` | spec | `LeanVerus.LraSeparation.conjQ` | [LraSeparation.lean](LraSeparation.lean) |  |
| `lra_rqc_philly::lra_const_view` | spec | `LeanVerus.Numeric.value` | [RealExpr.lean](RealExpr.lean) |  |
| `lra_rqc_philly::lra_disjoin` | spec | `CRV.lraDisjoinCore` | [LraSubstitution.lean](LraSubstitution.lean) |  |
| `lra_rqc_philly::lra_elim_one_ex_r` | spec | `CRV.elimOneExR_philly` | [LraCandidates.lean](LraCandidates.lean) |  |
| `lra_rqc_philly::lra_eq_vars` | spec | `LeanVerus.LraSeparation.eqVarsQ` | [LraSeparation.lean](LraSeparation.lean) |  |
| `lra_rqc_philly::lra_event_times_in_snapshot_spec` | spec | `LeanVerus.Trace.Storage.eventTimes` | [TraceMembership.lean](TraceMembership.lean) |  |
| `lra_rqc_philly::lra_ex_adom` | spec | `LeanVerus.LraSeparation.exAdomQ` | [LraSeparation.lean](LraSeparation.lean) |  |
| `lra_rqc_philly::lra_extract_linear_atom` | spec | `CRV.extractLinearTargetAtom` | [LraAffine.lean](LraAffine.lean) |  |
| `lra_rqc_philly::lra_extract_linear_poly` | spec | `CRV.extractLinearPoly` | [LraAffine.lean](LraAffine.lean) |  |
| `lra_rqc_philly::lra_formula_guarded_adom` | spec | `CRV.guardedAdomQ` | [LraSeparation.lean](LraSeparation.lean) |  |
| `lra_rqc_philly::lra_formula_horizon` | spec | `CRV.horizon` | [LraStructure.lean](LraStructure.lean) |  |
| `lra_rqc_philly::lra_formula_indices_fit` | spec | `LeanVerus.LraViews.formulaIndicesFit` | [LraViews.lean](LraViews.lean) |  |
| `lra_rqc_philly::lra_formula_linear_at` | spec | `CRV.isLinearTargetFormula` | [LraAffine.lean](LraAffine.lean) |  |
| `lra_rqc_philly::lra_formula_no_ex_r` | spec | `CRV.lraNoExR` | [LraStructure.lean](LraStructure.lean) |  |
| `lra_rqc_philly::lra_formula_view` | spec | `CRV.CoreFormula` | [RealAst.lean](RealAst.lean) | uninterp |
| `lra_rqc_philly::lra_formula_wf` | spec | `CRV.wellFormedQ` | [LraViews.lean](LraViews.lean) |  |
| `lra_rqc_philly::lra_horizon_add` | spec | `CRV.Horizon.add` | [LraStructure.lean](LraStructure.lean) |  |
| `lra_rqc_philly::lra_horizon_max` | spec | `CRV.Horizon.max` | [LraStructure.lean](LraStructure.lean) |  |
| `lra_rqc_philly::lra_lift_target` | spec | `LeanVerus.LraSubstitution.liftIndex` | [LraSubstitution.lean](LraSubstitution.lean) |  |
| `lra_rqc_philly::lra_no_bound_real_tp` | spec | `CRV.noBoundRealLraTpAux` | [LraStructure.lean](LraStructure.lean) |  |
| `lra_rqc_philly::lra_philly_compiled_spec` | spec | `LeanVerus.LraRuntime.compiled` | [LraRuntime.lean](LraRuntime.lean) |  |
| `lra_rqc_philly::lra_philly_eval_error_spec` | spec | `LeanVerus.LraRuntime.evalError` | [LraRuntime.lean](LraRuntime.lean) |  |
| `lra_rqc_philly::lra_philly_eval_sound_spec` | spec | `LeanVerus.LraRuntime.evalSound` | [LraRuntime.lean](LraRuntime.lean) |  |
| `lra_rqc_philly::lra_philly_input_error_spec` | spec | `LeanVerus.LraRuntime.inputError` | [LraRuntime.lean](LraRuntime.lean) |  |
| `lra_rqc_philly::lra_philly_plan_wf_spec` | spec | `LeanVerus.Plans.Collapsed.wfLra` | [Plans.lean](Plans.lean) |  |
| `lra_rqc_philly::lra_poly_constant` | spec | `CRV.polyConstant` | [LraStructure.lean](LraStructure.lean) |  |
| `lra_rqc_philly::lra_poly_indices_fit` | spec | `LeanVerus.LraViews.polyIndicesFit` | [LraViews.lean](LraViews.lean) |  |
| `lra_rqc_philly::lra_poly_no_target` | spec | `CRV.lraPolyNoTarget` | [LraSubstitution.lean](LraSubstitution.lean) |  |
| `lra_rqc_philly::lra_poly_view` | spec | `RV.Poly` | [RealExpr.lean](RealExpr.lean) |  |
| `lra_rqc_philly::lra_poly_wf` | spec | `LeanVerus.LraViews.polyWf` | [LraViews.lean](LraViews.lean) |  |
| `lra_rqc_philly::lra_query_formula_view` | spec | `CRV.QueryPlan` | [RealAst.lean](RealAst.lean) |  |
| `lra_rqc_philly::lra_rat_value` | spec | `LeanVerus.LraAffine.ratValue` | [LraAffine.lean](LraAffine.lean) |  |
| `lra_rqc_philly::lra_rel_indices_fit` | spec | `LeanVerus.LraViews.formulaIndicesFit` | [LraViews.lean](LraViews.lean) |  |
| `lra_rqc_philly::lra_rename_poly` | spec | `RV.Poly.rename` | [LraSubstitution.lean](LraSubstitution.lean) |  |
| `lra_rqc_philly::lra_separate_db` | spec | `CRV.separateLraDBWith` | [LraSeparation.lean](LraSeparation.lean) |  |
| `lra_rqc_philly::lra_separate_rel` | spec | `CRV.separateLraRelGo` | [LraSeparation.lean](LraSeparation.lean) |  |
| `lra_rqc_philly::lra_subst_unit` | spec | `LeanVerus.LraSubstitution.substUnit` | [LraSubstitution.lean](LraSubstitution.lean) |  |
| `lra_rqc_philly::lra_subst_virtual_point` | spec | `CRV.substLraVirtualPt` | [LraVirtual.lean](LraVirtual.lean) |  |
| `lra_rqc_philly::lra_template_candidate` | spec | `CRV.lraCandidatesCore` | [LraCandidates.lean](LraCandidates.lean) |  |
| `lra_rqc_philly::lra_times_in_data_domain_spec` | spec | `LeanVerus.Trace.Storage.timesInDataDomain` | [TraceMembership.lean](TraceMembership.lean) |  |
| `lra_rqc_philly::lra_truth_formula` | spec | `LeanVerus.LraSeparation.truthQ` | [LraSeparation.lean](LraSeparation.lean) |  |
| `lra_rqc_philly::lra_upper_span` | spec | `CRV.upperSpan` | [LraStructure.lean](LraStructure.lean) |  |
| `lra_rqc_philly::lra_virtual_after_cmp` | spec | `CRV.lraVSubstAfterAtom` | [Finite.lean](Finite.lean) |  |
| `lra_rqc_philly::lra_virtual_exact_cmp` | spec | `CRV.mkArithAtom` | [Finite.lean](Finite.lean) |  |
| `lra_rqc_philly::lra_virtual_neg_inf_cmp` | spec | `CRV.lraVSubstNegInfAtom` | [Finite.lean](Finite.lean) |  |
| `lra_rqc_philly::rqc_collapse_lra_philly` | exec | `CRV.rqcCollapseLraPhilly` | [LraRuntime.lean](LraRuntime.lean) | external |
| `lra_rqc_philly::rqc_collapse_lra_philly_spec` | spec | `CRV.rqcCollapseLraPhilly` | [LraViews.lean](LraViews.lean) |  |
| `lra_rqc_philly::try_eval_lra_philly_plan` | exec | `CRV.evalLraPhillyPlan` | [LraRuntime.lean](LraRuntime.lean) | external |
| `nra_compiler::NraCTRAPlan::body` | exec | `CRV.NraCTRAPlan.body` | [Plans.lean](Plans.lean) |  |
| `nra_compiler::NraCTRAPlan::body_spec` | spec | `CRV.NraCTRAPlan.body` | [Plans.lean](Plans.lean) |  |
| `nra_compiler::NraCTRAPlan::future` | exec | `CRV.NraCTRAPlan.future` | [Plans.lean](Plans.lean) |  |
| `nra_compiler::NraCTRAPlan::future_spec` | spec | `CRV.NraCTRAPlan.future` | [Plans.lean](Plans.lean) |  |
| `nra_compiler::NraCTRAPlan::past` | exec | `CRV.NraCTRAPlan.past` | [Plans.lean](Plans.lean) |  |
| `nra_compiler::NraCTRAPlan::past_spec` | spec | `CRV.NraCTRAPlan.past` | [Plans.lean](Plans.lean) |  |
| `nra_compiler::NraCTRAPlan::wf` | spec | `LeanVerus.Plans.Plan.wf` | [Plans.lean](Plans.lean) |  |
| `nra_compiler::NraExecutableQuery::min_env_len` | exec | `LeanVerus.NraPlan.queryDemand` | [NraPlan.lean](NraPlan.lean) |  |
| `nra_compiler::QFPolyFormula::eval_rat_wf` | exec | `CRV.QFPolyFormula.evalQ_iff` | [NraPlan.lean](NraPlan.lean) |  |
| `nra_compiler::QFPolyFormula::min_env_len_at_u128` | exec | `LeanVerus.NraPlan.qfDemand` | [NraPlan.lean](NraPlan.lean) |  |
| `nra_compiler::clone_poly` | exec | `RV.Poly` | [NraPlan.lean](NraPlan.lean) |  |
| `nra_compiler::compile_nra` | exec | `CRV.compileNRA_sound` | [NraPlan.lean](NraPlan.lean) | external |
| `nra_compiler::eval_nra_plan` | exec | `LeanVerus.NraPlan.evalNraPlan_slice` | [NraPlan.lean](NraPlan.lean) | external |
| `nra_compiler::eval_nra_plan_spec` | spec | `LeanVerus.NraPlan.evalNraPlan_slice` | [NraPlan.lean](NraPlan.lean) | uninterp |
| `nra_compiler::eval_nra_real_projection` | external | `LeanVerus.NraPlan.queryFormula_sat` | [NraPlan.lean](NraPlan.lean) |  |
| `nra_compiler::eval_nra_spec` | spec | `CRV.CoreFormula.sat` | [NraPlan.lean](NraPlan.lean) | uninterp |
| `nra_compiler::nra_no_real_projection` | spec | `LeanVerus.NraPlan.projectionFree` | [NraPlan.lean](NraPlan.lean) |  |
| `nra_compiler::nra_qf_eval_model` | spec | `CRV.QFPolyFormula.evalQ_iff` | [NraPlan.lean](NraPlan.lean) |  |
| `nra_compiler::nra_qf_formula_spec` | spec | `LeanVerus.NraPlan.qfFormula` | [NraPlan.lean](NraPlan.lean) |  |
| `nra_compiler::nra_query_formula_spec` | spec | `LeanVerus.NraPlan.queryFormula` | [NraPlan.lean](NraPlan.lean) |  |
| `nra_compiler::nra_query_is_wf` | exec | `LeanVerus.NraPlan.queryWf_iff` | [NraPlan.lean](NraPlan.lean) | external |
| `nra_compiler::nra_query_min_env_spec` | spec | `LeanVerus.NraPlan.queryDemand` | [NraPlan.lean](NraPlan.lean) | uninterp |
| `nra_compiler::nra_query_wf_spec` | spec | `LeanVerus.NraPlan.queryWf_iff` | [NraPlan.lean](NraPlan.lean) | uninterp |
| `nra_interval_filter::BoolNRA::eval_rat` | exec | `CRV.BoolNRA.eval` | [NraPrimitives.lean](NraPrimitives.lean) |  |
| `nra_interval_filter::BoolNRA::eval_rat_wf` | exec | `CRV.BoolNRA.eval` | [NraPrimitives.lean](NraPrimitives.lean) |  |
| `nra_interval_filter::UniPolyRat::cauchy_bound` | exec | `LeanVerus.NraPrimitives.sample_bound` | [NraPrimitives.lean](NraPrimitives.lean) |  |
| `nra_interval_filter::UniPolyRat::eval_rat` | exec | `CRV.evalPolyR` | [NraPrimitives.lean](NraPrimitives.lean) |  |
| `nra_interval_filter::and3` | exec | `CRV.IntervalBool3.and` | [Finite.lean](Finite.lean) |  |
| `nra_interval_filter::and3_spec` | spec | `CRV.IntervalBool3.and` | [Finite.lean](Finite.lean) |  |
| `nra_interval_filter::filter_bool_nra_software` | exec | `LeanVerus.FiniteFallback.filter_is_sound` | [FiniteFallback.lean](FiniteFallback.lean) | external |
| `nra_interval_filter::filter_verdict_sound_spec` | spec | `LeanVerus.FiniteFallback.verdictSound` | [FiniteFallback.lean](FiniteFallback.lean) |  |
| `nra_interval_filter::grid_intervals_wf_spec` | spec | `LeanVerus.CoreRepresentation.gridWf` | [Representation.lean](Representation.lean) |  |
| `nra_interval_filter::has_tail_witness` | exec | `LeanVerus.CoreRepresentation.eitherTail_implies_decide` | [Representation.lean](Representation.lean) |  |
| `nra_interval_filter::info_le3_spec` | spec | `LeanVerus.Finite.kleeneInfoLe` | [Finite.lean](Finite.lean) |  |
| `nra_interval_filter::kleene3_consistent_spec` | spec | `LeanVerus.Finite.kleeneConsistent` | [Finite.lean](Finite.lean) |  |
| `nra_interval_filter::lemma_and3_monotone` | proof | `LeanVerus.Finite.kleene_and_monotone` | [Finite.lean](Finite.lean) |  |
| `nra_interval_filter::lemma_and3_sound` | proof | `LeanVerus.Finite.kleene_and_sound` | [Finite.lean](Finite.lean) |  |
| `nra_interval_filter::lemma_filter_sound_fallback_eq_decide` | proof | `LeanVerus.FiniteFallback.resolve_sound` | [FiniteFallback.lean](FiniteFallback.lean) |  |
| `nra_interval_filter::lemma_fraction_arith` | proof | `_private.NraPlan.0.LeanVerus.NraPlan.rational_product_model` | [NraPlan.lean](NraPlan.lean) |  |
| `nra_interval_filter::lemma_not3_monotone` | proof | `LeanVerus.Finite.kleene_neg_monotone` | [Finite.lean](Finite.lean) |  |
| `nra_interval_filter::lemma_not3_sound` | proof | `LeanVerus.Finite.kleene_neg_sound` | [Finite.lean](Finite.lean) |  |
| `nra_interval_filter::lemma_or3_monotone` | proof | `LeanVerus.Finite.kleene_or_monotone` | [Finite.lean](Finite.lean) |  |
| `nra_interval_filter::lemma_or3_sound` | proof | `LeanVerus.Finite.kleene_or_sound` | [Finite.lean](Finite.lean) |  |
| `nra_interval_filter::not3` | exec | `CRV.IntervalBool3.neg` | [Finite.lean](Finite.lean) |  |
| `nra_interval_filter::not3_spec` | spec | `CRV.IntervalBool3.neg` | [Finite.lean](Finite.lean) |  |
| `nra_interval_filter::nra_tail_sign_poly_spec` | spec | `LeanVerus.NraPrimitives.tailModel_eq` | [NraPrimitives.lean](NraPrimitives.lean) |  |
| `nra_interval_filter::nra_trim_coeffs_spec` | spec | `CRV.trimPolyQ` | [NraPrimitives.lean](NraPrimitives.lean) |  |
| `nra_interval_filter::or3` | exec | `CRV.IntervalBool3.or` | [Finite.lean](Finite.lean) |  |
| `nra_interval_filter::or3_spec` | spec | `CRV.IntervalBool3.or` | [Finite.lean](Finite.lean) |  |
| `nra_interval_filter::resolve_nra_batch_with_fallback` | exec | `LeanVerus.FiniteFallback.resolveBatch_sound` | [FiniteFallback.lean](FiniteFallback.lean) |  |
| `nra_interval_filter::resolve_nra_filter_with_fallback` | exec | `LeanVerus.FiniteFallback.resolve_sound` | [FiniteFallback.lean](FiniteFallback.lean) |  |
| `nra_interval_filter::tail_sign_at_inf` | exec | `LeanVerus.CoreRepresentation.tailSign_implies_decide` | [Representation.lean](Representation.lean) | external |
| `nra_interval_filter::tail_sign_implies_exists_spec` | spec | `LeanVerus.CoreRepresentation.tailSign_implies_decide` | [Representation.lean](Representation.lean) |  |
| `nra_interval_filter::tail_sign_spec` | spec | `CRV.evalTailSignPos` | [NraPrimitives.lean](NraPrimitives.lean) | uninterp |
| `nra_rqc::BoolNRA::is_wf` | exec | `CRV.BoolNRA.polysOf` | [NraPrimitives.lean](NraPrimitives.lean) |  |
| `nra_rqc::Sign3::from_rat` | exec | `CRV.Sign3.ofRat` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::Sign3::mul_sign` | exec | `CRV.Sign3.mul` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::Sign3::neg_sign` | exec | `LeanVerus.Finite.negateSign` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::Sign3::pow_sign` | exec | `CRV.Sign3.pow` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::UniPolyRat::first_malformed_coeff` | exec | `LeanVerus.NraPrimitives.firstInvalid_spec` | [NraPrimitives.lean](NraPrimitives.lean) |  |
| `nra_rqc::UniPolyRat::is_wf` | exec | `LeanVerus.NraPrimitives.firstInvalid_spec` | [NraPrimitives.lean](NraPrimitives.lean) |  |
| `nra_rqc::bool_nra_eval_spec` | spec | `CRV.BoolNRA.eval` | [NraPrimitives.lean](NraPrimitives.lean) |  |
| `nra_rqc::bool_nra_is_wf` | exec | `CRV.BoolNRA.polysOf` | [NraPrimitives.lean](NraPrimitives.lean) | external |
| `nra_rqc::bool_nra_linear_spec` | spec | `CRV.BoolNRA.polysOf` | [NraPrimitives.lean](NraPrimitives.lean) |  |
| `nra_rqc::bool_nra_wf_spec` | spec | `CRV.BoolNRA.polysOf` | [NraPrimitives.lean](NraPrimitives.lean) | uninterp |
| `nra_rqc::checked_univariate` | exec | `CRV.evalParam_ofPolyOption` | [NraPlan.lean](NraPlan.lean) |  |
| `nra_rqc::cmp_holds_sign` | exec | `CRV.CmpOp.holdsSign` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::cmp_holds_sign_spec` | spec | `CRV.CmpOp.holdsSign` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::decide_linear_1` | exec | `CRV.nraDecide1_sound` | [NraPrimitives.lean](NraPrimitives.lean) |  |
| `nra_rqc::decide_sturm_residual` | external | `CRV.nraDecide1_sound` | [NraPrimitives.lean](NraPrimitives.lean) |  |
| `nra_rqc::hormander_interval_split` | exec | `LeanVerus.Finite.hormanderSplit` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::hormander_interval_split_spec` | spec | `LeanVerus.Finite.hormanderSplit` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::lemma_cmp_holds_sign_iff` | proof | `LeanVerus.Finite.holdsSign_iff_rat` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::lemma_hormander_interval_split_sound` | proof | `LeanVerus.Finite.hormanderSplit_sound` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::lemma_mul_sign_assoc` | proof | `CRV.Sign3.mul_assoc` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::lemma_mul_sign_comm` | proof | `CRV.Sign3.mul_comm` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::lemma_mul_sign_self_nonzero` | proof | `CRV.Sign3.mul_self_of_ne_zero` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::lemma_pow_sign_nonzero` | proof | `CRV.Sign3.pow_ne_zero` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::lemma_pow_sign_parity` | proof | `LeanVerus.Finite.signPower_parity` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::lemma_sign_of_rat_mul` | proof | `LeanVerus.Finite.signOfRatMul` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::lemma_sign_of_rat_neg` | proof | `LeanVerus.Finite.signOfRatNeg` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::mul_sign_spec` | spec | `CRV.Sign3.mul` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::neg_sign_spec` | spec | `LeanVerus.Finite.negateSign` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::nra_decide_1` | exec | `CRV.nraDecide1_sound` | [NraPrimitives.lean](NraPrimitives.lean) | external |
| `nra_rqc::nra_decide_1_spec` | spec | `CRV.nraDecide1_sound` | [NraPrimitives.lean](NraPrimitives.lean) | uninterp |
| `nra_rqc::nra_eval_poly_spec` | spec | `CRV.evalPolyR` | [NraPrimitives.lean](NraPrimitives.lean) |  |
| `nra_rqc::pow_sign_spec` | spec | `CRV.Sign3.pow` | [Finite.lean](Finite.lean) |  |
| `nra_rqc::sign_of_rat_spec` | spec | `CRV.Sign3.ofRat` | [Finite.lean](Finite.lean) |  |
| `num::BigRat::den_is_positive` | exec | `LeanVerus.Big.denominatorPositive` | [Big.lean](Big.lean) |  |
| `num::BigRat::value_spec` | spec | `LeanVerus.Big.BigRatRep.valueSpec` | [Big.lean](Big.lean) |  |
| `num::ExactRat::add` | exec | `LeanVerus.Numeric.rat_add` | [Numeric.lean](Numeric.lean) | external |
| `num::ExactRat::clone_rat` | exec | `LeanVerus.Big.cloneRep_view` | [Big.lean](Big.lean) | external |
| `num::ExactRat::cmp_rat` | exec | `LeanVerus.Rational.compareRat` | [Rational.lean](Rational.lean) |  |
| `num::ExactRat::div_checked` | exec | `LeanVerus.Numeric.rat_div_ok_iff` | [Numeric.lean](Numeric.lean) | external |
| `num::ExactRat::eq_rat` | exec | `LeanVerus.Numeric.rat_eq` | [Numeric.lean](Numeric.lean) | external |
| `num::ExactRat::exact_sqrt` | exec | `LeanVerus.Rational.squareWitness_iff` | [Rational.lean](Rational.lean) |  |
| `num::ExactRat::from_i128` | exec | `LeanVerus.Numeric.rat_of_int` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::from_i64` | exec | `LeanVerus.Numeric.rat_of_int` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::is_positive` | exec | `LeanVerus.Numeric.rat_is_positive` | [Numeric.lean](Numeric.lean) | external |
| `num::ExactRat::is_zero` | exec | `LeanVerus.Numeric.rat_is_zero` | [Numeric.lean](Numeric.lean) | external |
| `num::ExactRat::le_rat` | exec | `LeanVerus.Numeric.rat_le` | [Numeric.lean](Numeric.lean) | external |
| `num::ExactRat::lemma_rat_add_congr` | proof | `LeanVerus.Numeric.lemma_rat_add_congr` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::lemma_rat_eq_trans` | proof | `LeanVerus.Numeric.lemma_rat_eq_trans` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::lemma_rat_le_lt_trans` | proof | `LeanVerus.Numeric.lemma_rat_le_lt_trans` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::lemma_rat_le_trans` | proof | `LeanVerus.Numeric.lemma_rat_le_trans` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::lemma_rat_lt_add_one` | proof | `LeanVerus.Numeric.lemma_rat_lt_add_one` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::lemma_rat_lt_le_trans` | proof | `LeanVerus.Numeric.lemma_rat_lt_le_trans` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::lemma_rat_lt_trans` | proof | `LeanVerus.Numeric.lemma_rat_lt_trans` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::lemma_rat_mid_between` | proof | `LeanVerus.Numeric.lemma_rat_mid_between` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::lemma_rat_mid_eq` | proof | `LeanVerus.Numeric.lemma_rat_mid_eq` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::lemma_rat_mul_congr` | proof | `LeanVerus.Numeric.lemma_rat_mul_congr` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::lemma_rat_order_total` | proof | `LeanVerus.Numeric.lemma_rat_order_total` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::lemma_rat_sub_one_lt` | proof | `LeanVerus.Numeric.lemma_rat_sub_one_lt` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::lt_rat` | exec | `LeanVerus.Numeric.rat_lt` | [Numeric.lean](Numeric.lean) | external |
| `num::ExactRat::midpoint` | exec | `LeanVerus.Numeric.rat_mid` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::mul` | exec | `LeanVerus.Numeric.rat_mul` | [Numeric.lean](Numeric.lean) | external |
| `num::ExactRat::neg` | exec | `LeanVerus.Numeric.rat_neg` | [Numeric.lean](Numeric.lean) | external |
| `num::ExactRat::new` | exec | `LeanVerus.Numeric.rat_new_pos_iff` | [Numeric.lean](Numeric.lean) | external |
| `num::ExactRat::one` | exec | `LeanVerus.Numeric.rat_one` | [Numeric.lean](Numeric.lean) |  |
| `num::ExactRat::sub` | exec | `LeanVerus.Numeric.rat_sub` | [Numeric.lean](Numeric.lean) | external |
| `num::ExactRat::view_rat` | spec | `LeanVerus.CoreRepresentation.ExactRat.viewRat` | [Representation.lean](Representation.lean) |  |
| `num::ExactRat::wf` | spec | `LeanVerus.CoreRepresentation.ExactRat.wf` | [Representation.lean](Representation.lean) |  |
| `num::ExactRat::zero` | exec | `LeanVerus.Numeric.rat_zero` | [Numeric.lean](Numeric.lean) |  |
| `num::big_rat_view` | spec | `LeanVerus.Big.bigRatView` | [Big.lean](Big.lean) | uninterp |
| `num::rat_add` | spec | `LeanVerus.Numeric.rat_add` | [Numeric.lean](Numeric.lean) |  |
| `num::rat_cmp_keys` | spec | `LeanVerus.Rational.rat_cmp_keys` | [Rational.lean](Rational.lean) |  |
| `num::rat_eq` | spec | `LeanVerus.Numeric.rat_eq` | [Numeric.lean](Numeric.lean) |  |
| `num::rat_le` | spec | `LeanVerus.Numeric.rat_le` | [Numeric.lean](Numeric.lean) |  |
| `num::rat_lt` | spec | `LeanVerus.Numeric.rat_lt` | [Numeric.lean](Numeric.lean) |  |
| `num::rat_mid` | spec | `LeanVerus.Numeric.rat_mid` | [Numeric.lean](Numeric.lean) |  |
| `num::rat_mul` | spec | `LeanVerus.Numeric.rat_mul` | [Numeric.lean](Numeric.lean) |  |
| `num::rat_neg` | spec | `LeanVerus.Numeric.rat_neg` | [Numeric.lean](Numeric.lean) |  |
| `num::rat_sub` | spec | `LeanVerus.Numeric.rat_sub` | [Numeric.lean](Numeric.lean) |  |
| `num::rat_wf` | spec | `LeanVerus.Numeric.rat_wf` | [Numeric.lean](Numeric.lean) |  |
| `num::rat_zero` | spec | `LeanVerus.Numeric.rat_zero` | [Numeric.lean](Numeric.lean) |  |
| `rqc::CmpOp::eval_rat` | exec | `CRV.CmpOp.eval` | [Frontend.lean](Frontend.lean) |  |
| `rqc::CmpOp::eval_rat_spec` | spec | `CRV.CmpOp.eval` | [Frontend.lean](Frontend.lean) |  |
| `rqc::CmpOp::rev` | exec | `CRV.CmpOp.rev` | [Frontend.lean](Frontend.lean) |  |
| `rqc::CmpOp::rev_spec` | spec | `CRV.CmpOp.rev` | [Frontend.lean](Frontend.lean) |  |
| `rqc::ConjBounds::combine` | exec | `CRV.ConjBounds.combine` | [RqcExtras.lean](RqcExtras.lean) |  |
| `rqc::ConjBounds::empty_true` | exec | `LeanVerus.RqcExtras.emptyConjQ` | [RqcExtras.lean](RqcExtras.lean) |  |
| `rqc::ConjBounds::push_sign_split` | exec | `LeanVerus.RqcExtras.pushConjQ` | [RqcExtras.lean](RqcExtras.lean) |  |
| `rqc::LinearAtom1D::eval_rat` | exec | `CRV.LinearAtom1D.eval` | [RqcExtras.lean](RqcExtras.lean) |  |
| `rqc::LinearAtom1D::root` | exec | `CRV.LinearAtom1D.root` | [RqcExtras.lean](RqcExtras.lean) |  |
| `rqc::LinearAtom1D::wf` | spec | `LeanVerus.Frontend.Representation.LinearAtom.wf` | [Frontend.lean](Frontend.lean) |  |
| `rqc::LowerBound::clone_bound` | exec | `id` | [RqcExtras.lean](RqcExtras.lean) |  |
| `rqc::LowerBound::le_bound` | exec | `LeanVerus.Frontend.lowerLeQ` | [Frontend.lean](Frontend.lean) |  |
| `rqc::LowerBound::le_spec` | spec | `LeanVerus.Frontend.lowerLeQ` | [Frontend.lean](Frontend.lean) |  |
| `rqc::LowerBound::max_bound` | exec | `LeanVerus.Frontend.maxLowerQ` | [Frontend.lean](Frontend.lean) |  |
| `rqc::LowerBound::satisfies_spec` | spec | `CRV.LowerBound.satisfies` | [Frontend.lean](Frontend.lean) |  |
| `rqc::LowerBound::wf` | spec | `LeanVerus.Frontend.Representation.LowerBound.wf` | [Frontend.lean](Frontend.lean) |  |
| `rqc::SignSplitBound::holds_rat_spec` | spec | `LeanVerus.Frontend.Representation.signSplitHoldsQ` | [Frontend.lean](Frontend.lean) |  |
| `rqc::SignSplitBound::wf` | spec | `LeanVerus.Frontend.Representation.SignSplitBound.wf` | [Frontend.lean](Frontend.lean) |  |
| `rqc::UpperBound::clone_bound` | exec | `id` | [RqcExtras.lean](RqcExtras.lean) |  |
| `rqc::UpperBound::le_bound` | exec | `LeanVerus.Frontend.upperLeQ` | [Frontend.lean](Frontend.lean) |  |
| `rqc::UpperBound::le_spec` | spec | `LeanVerus.Frontend.upperLeQ` | [Frontend.lean](Frontend.lean) |  |
| `rqc::UpperBound::min_bound` | exec | `LeanVerus.Frontend.minUpperQ` | [Frontend.lean](Frontend.lean) |  |
| `rqc::UpperBound::satisfies_spec` | spec | `CRV.UpperBound.satisfies` | [Frontend.lean](Frontend.lean) |  |
| `rqc::UpperBound::wf` | spec | `LeanVerus.Frontend.Representation.UpperBound.wf` | [Frontend.lean](Frontend.lean) |  |
| `rqc::build_sample_points` | exec | `LeanVerus.RqcExtras.sampleOutputFacts` | [RqcExtras.lean](RqcExtras.lean) |  |
| `rqc::contains_rat_elem` | spec | `LeanVerus.Frontend.containsRatElemQ` | [Frontend.lean](Frontend.lean) |  |
| `rqc::fold_max_lower_spec` | spec | `LeanVerus.RqcExtras.foldLowerQ` | [RqcExtras.lean](RqcExtras.lean) |  |
| `rqc::fold_min_upper_spec` | spec | `LeanVerus.RqcExtras.foldUpperQ` | [RqcExtras.lean](RqcExtras.lean) |  |
| `rqc::helly_decide` | exec | `LeanVerus.RqcExtras.hellySpecQ` | [RqcExtras.lean](RqcExtras.lean) |  |
| `rqc::helly_decide_bounds` | exec | `LeanVerus.Frontend.hellyDecisionQ` | [Frontend.lean](Frontend.lean) |  |
| `rqc::helly_decide_bounds_spec` | spec | `LeanVerus.Frontend.hellyDecisionQ` | [Frontend.lean](Frontend.lean) |  |
| `rqc::helly_spec` | spec | `LeanVerus.RqcExtras.hellySpecQ` | [RqcExtras.lean](RqcExtras.lean) |  |
| `rqc::is_closed_singleton_spec` | spec | `LeanVerus.Frontend.closedSingletonQ` | [Frontend.lean](Frontend.lean) |  |
| `rqc::lemma_le_lower_trans` | proof | `LeanVerus.Frontend.lowerLeQ_trans` | [Frontend.lean](Frontend.lean) |  |
| `rqc::lemma_le_upper_trans` | proof | `LeanVerus.Frontend.upperLeQ_trans` | [Frontend.lean](Frontend.lean) |  |
| `rqc::sign_split_bound` | exec | `CRV.signSplitBoundQ` | [Frontend.lean](Frontend.lean) |  |
| `rqc::sign_split_bound_spec` | spec | `CRV.signSplitBoundQ` | [Frontend.lean](Frontend.lean) |  |
| `rqc::sort_and_dedup_roots` | private exec | `LeanVerus.SortDedup.sortFacts` | [SortDedup.lean](SortDedup.lean) |  |
| `rqc::sorted_root_indices` | exec | `LeanVerus.SortDedup.sortedRootIndicesFacts` | [SortDedup.lean](SortDedup.lean) |  |
| `rqc::strictly_increasing_spec` | spec | `List.Pairwise` | [RqcExtras.lean](RqcExtras.lean) |  |
| `trace::IndexedTrace::active_domain_values` | exec | `LeanVerus.Snapshot.enumerates` | [Snapshot.lean](Snapshot.lean) | external |
| `trace::IndexedTrace::base_idx` | exec | `LeanVerus.Trace.Storage.baseIdx` | [Trace.lean](Trace.lean) |  |
| `trace::IndexedTrace::base_idx_spec` | spec | `LeanVerus.Trace.Storage.baseIdx` | [Trace.lean](Trace.lean) |  |
| `trace::IndexedTrace::global_idx` | exec | `LeanVerus.Trace.Storage.globalIdx` | [Trace.lean](Trace.lean) |  |
| `trace::IndexedTrace::is_strict_mono` | exec | `LeanVerus.Trace.strictMonoTimes` | [Trace.lean](Trace.lean) |  |
| `trace::IndexedTrace::is_wf` | exec | `LeanVerus.Trace.Storage.wfRat` | [Trace.lean](Trace.lean) |  |
| `trace::IndexedTrace::slice_trace` | exec | `LeanVerus.Trace.Storage.slicePost` | [TraceWindows.lean](TraceWindows.lean) |  |
| `trace::IndexedTrace::snapshots` | exec | `LeanVerus.Trace.Storage.snapshots` | [Trace.lean](Trace.lean) |  |
| `trace::IndexedTrace::snapshots_spec` | spec | `LeanVerus.Trace.Storage.snapshots` | [Trace.lean](Trace.lean) |  |
| `trace::IndexedTrace::try_new` | exec | `LeanVerus.Trace.Storage.tryNewPost` | [TraceWindows.lean](TraceWindows.lean) |  |
| `trace::IndexedTrace::ts` | exec | `LeanVerus.Trace.Storage.times` | [Trace.lean](Trace.lean) |  |
| `trace::IndexedTrace::ts_spec` | spec | `LeanVerus.Trace.Storage.times` | [Trace.lean](Trace.lean) |  |
| `trace::IndexedTrace::wf` | spec | `LeanVerus.Trace.Storage.wfRat` | [Trace.lean](Trace.lean) |  |
| `trace::IndexedTrace::wf_spec` | spec | `LeanVerus.Trace.Storage.wfRat` | [Trace.lean](Trace.lean) |  |
| `trace::Snapshot::holds_wf` | exec | `LeanVerus.Snapshot.holds` | [Snapshot.lean](Snapshot.lean) |  |
| `trace::Snapshot::relations` | exec | `LeanVerus.Snapshot.Store.relations` | [Snapshot.lean](Snapshot.lean) |  |
| `trace::Snapshot::relations_spec` | spec | `LeanVerus.Snapshot.Store.relations` | [Snapshot.lean](Snapshot.lean) |  |
| `trace::Snapshot::tuples_for` | exec | `_private.Snapshot.0.LeanVerus.Snapshot.lookupRows_firstNamed` | [Snapshot.lean](Snapshot.lean) |  |
| `trace::all_snapshot_values_wf` | spec | `LeanVerus.Trace.allSnapshotValuesWf` | [Trace.lean](Trace.lean) |  |
| `trace::clone_snapshot` | private exec | `LeanVerus.Big.cloneRep_view` | [Big.lean](Big.lean) |  |
| `trace::exact_rat_is_wf` | exec | `LeanVerus.Numeric.rat_wf` | [Snapshot.lean](Snapshot.lean) | external |
| `trace::lemma_rat_add_window_bounds` | proof | `LeanVerus.Trace.lemma_rat_add_window_bounds` | [TraceMembership.lean](TraceMembership.lean) |  |
| `trace::lemma_rat_sub_window_bounds` | proof | `LeanVerus.Trace.lemma_rat_sub_window_bounds` | [TraceMembership.lean](TraceMembership.lean) |  |
| `trace::lemma_trace_slice` | proof | `LeanVerus.Trace.Storage.slicePost_of_window` | [TraceWindows.lean](TraceWindows.lean) |  |
| `trace::monotone_times_spec` | spec | `LeanVerus.Trace.monotoneTimes` | [Trace.lean](Trace.lean) |  |
| `trace::snapshot_contains_rat` | spec | `LeanVerus.Snapshot.containsRat` | [Snapshot.lean](Snapshot.lean) | uninterp |
| `trace::snapshot_contains_real` | spec | `LeanVerus.Snapshot.containsReal` | [Snapshot.lean](Snapshot.lean) |  |
| `trace::snapshot_holds_spec` | spec | `LeanVerus.Snapshot.holds` | [Snapshot.lean](Snapshot.lean) |  |
| `trace::snapshot_is_wf` | exec | `LeanVerus.Snapshot.wellFormed` | [Snapshot.lean](Snapshot.lean) | external |
| `trace::snapshot_wf_spec` | spec | `LeanVerus.Snapshot.wellFormed` | [Snapshot.lean](Snapshot.lean) | uninterp |
| `trace::strict_mono_times_spec` | spec | `LeanVerus.Trace.strictMonoTimes` | [Trace.lean](Trace.lean) |  |
| `trace::trace_active_domain_contains` | spec | `LeanVerus.Trace.Storage.dataDomainContains` | [TraceWindows.lean](TraceWindows.lean) |  |
| `trace::window_bounds` | spec | `LeanVerus.Trace.planWindow` | [TraceWindows.lean](TraceWindows.lean) |  |

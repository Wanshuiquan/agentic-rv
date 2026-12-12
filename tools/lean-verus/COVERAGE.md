# crv-core 规格编译覆盖清单

由 `./tools/lean-verus/run.sh write` 生成。各列为生成数 / 声明数。统计普通与受限公开的顶层函数及固有方法，包括 `verus!` 块。未展开其他宏，不计私有函数、测试及隐式可见的 trait 实现。

前三列只计有定义且非外部的 Verus 声明。exec 和 proof 生成签名与合约，保留原函数体。external 为信任边界，生成签名不会证明其实现。uninterp 为无解释规格。Rust 列为 Verus 块外的函数。覆盖率不表示翻译已经证明保持语义。

| 模块 | spec | exec | proof | external | uninterp | Rust |
|---|---:|---:|---:|---:|---:|---:|
| ast_macros | — | — | — | — | — | 0/2 |
| compiler | 5/5 | 3/3 | — | 0/4 | 0/6 | 0/67 |
| formula | 2/2 | 3/3 | — | — | — | 0/42 |
| int_num | 1/1 | 6/6 | — | 12/13 | 0/1 | 0/8 |
| interval | 6/6 | 8/8 | 2/2 | — | — | — |
| iter_json | — | — | — | — | — | 0/23 |
| lia_compiler | 11/11 | 11/11 | — | 0/4 | 0/5 | 0/99 |
| lia_rqc | 8/8 | 7/7 | 10/10 | — | — | 0/16 |
| lia_rqc_philly | 28/28 | 7/7 | 8/8 | 0/6 | 0/7 | 0/1 |
| lib | — | — | — | — | — | — |
| lra_rqc_philly | 63/63 | 10/10 | 6/6 | 0/6 | 0/2 | 0/1 |
| nra_compiler | 4/4 | 3/3 | — | 0/3 | 0/4 | 0/72 |
| nra_interval_filter | 8/8 | 5/5 | 7/7 | 0/2 | 0/1 | — |
| nra_rqc | 6/6 | 6/6 | 9/9 | 0/2 | 0/2 | 0/67 |
| num | 12/12 | 5/5 | 12/12 | 11/12 | 0/1 | 0/9 |
| online_classifier | — | — | — | — | — | 0/28 |
| rqc | 19/19 | 17/17 | 2/2 | — | — | 0/5 |
| trace | 9/9 | 8/8 | 2/2 | 0/3 | 0/2 | 0/12 |
| **总计** | 182/182 | 99/99 | 58/58 | 23/55 | 0/31 | 0/452 |

## 直接来源

按生成器登记的主声明分组。原工程声明也可能使用专用翻译规则，模型可能另有定理连接原工程。此表不统计已证明语义等价的数量。

| 来源 | spec | exec | proof | external |
|---|---:|---:|---:|---:|
| Lean 库声明 | 1 | 2 | 0 | 0 |
| 原工程声明 | 74 | 38 | 7 | 0 |
| 工具内的 Lean 模型或定理 | 107 | 59 | 51 | 23 |

## 已生成的声明

全量未覆盖项见运行后生成的 `.tmp/lean-verus/inventory.jsonl`。

| Rust 声明 | 类别 | Lean 来源 | 编译入口 |
|---|---|---|---|
| `compiler::CTRAPlan::body` | exec | `CRV.CTRAPlan.body` | [Plans.lean](Plans.lean) |
| `compiler::CTRAPlan::body_spec` | spec | `CRV.CTRAPlan.body` | [Plans.lean](Plans.lean) |
| `compiler::CTRAPlan::future` | exec | `CRV.CTRAPlan.future` | [Plans.lean](Plans.lean) |
| `compiler::CTRAPlan::future_spec` | spec | `CRV.CTRAPlan.future` | [Plans.lean](Plans.lean) |
| `compiler::CTRAPlan::past` | exec | `CRV.CTRAPlan.past` | [Plans.lean](Plans.lean) |
| `compiler::CTRAPlan::past_spec` | spec | `CRV.CTRAPlan.past` | [Plans.lean](Plans.lean) |
| `compiler::CTRAPlan::wf` | spec | `LeanVerus.Plans.Plan.wf` | [Plans.lean](Plans.lean) |
| `compiler::env_rat_wf` | spec | `LeanVerus.CoreRepresentation.envRatWf` | [Representation.lean](Representation.lean) |
| `formula::HorizonPair::is_finite_spec` | spec | `LeanVerus.CoreRepresentation.HorizonPair.isFinite` | [Representation.lean](Representation.lean) |
| `formula::HorizonPair::wf` | spec | `LeanVerus.CoreRepresentation.HorizonPair.wf` | [Representation.lean](Representation.lean) |
| `formula::horizon_add` | exec | `CRV.Horizon.add` | [Horizon.lean](Horizon.lean) |
| `formula::horizon_max` | exec | `CRV.Horizon.max` | [Horizon.lean](Horizon.lean) |
| `formula::interval_upper_span` | exec | `CRV.upperSpan` | [Horizon.lean](Horizon.lean) |
| `int_num::ExactInt::abs_int` | exec | `LeanVerus.Numeric.int_abs` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::add` | external | `LeanVerus.Numeric.int_add` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::div_rem_euclid_pos` | external | `LeanVerus.Numeric.int_euclid_ok_iff` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::eq_int` | external | `LeanVerus.Numeric.int_eq` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::from_i128` | exec | `LeanVerus.Numeric.int_of_int` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::from_i64` | exec | `LeanVerus.Numeric.int_of_int` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::from_usize` | exec | `LeanVerus.Numeric.int_of_int` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::is_negative` | external | `LeanVerus.Numeric.int_is_negative` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::is_positive` | external | `LeanVerus.Numeric.int_is_positive` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::is_zero` | external | `LeanVerus.Numeric.int_is_zero` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::le_int` | external | `LeanVerus.Numeric.int_le` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::lt_int` | external | `LeanVerus.Numeric.int_lt` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::mul` | external | `LeanVerus.Numeric.int_mul` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::neg` | external | `LeanVerus.Numeric.int_neg` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::one` | exec | `LeanVerus.Numeric.int_one` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::sub` | external | `LeanVerus.Numeric.int_sub` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::try_to_usize` | external | `LeanVerus.Numeric.int_usize_reject_iff` | [Numeric.lean](Numeric.lean) |
| `int_num::ExactInt::view_int` | spec | `LeanVerus.CoreRepresentation.ExactInt.viewInt` | [Representation.lean](Representation.lean) |
| `int_num::ExactInt::zero` | exec | `LeanVerus.Numeric.int_zero` | [Numeric.lean](Numeric.lean) |
| `interval::Interval::clone_interval` | exec | `LeanVerus.Interval.cloneQ` | [Interval.lean](Interval.lean) |
| `interval::Interval::closed` | exec | `RV.Interval.closed` | [Interval.lean](Interval.lean) |
| `interval::Interval::closed_point` | exec | `RV.Interval.point` | [Interval.lean](Interval.lean) |
| `interval::Interval::contains` | exec | `CRV.containsQ` | [Frontend.lean](Frontend.lean) |
| `interval::Interval::contains_rat_spec` | spec | `CRV.containsQ` | [Frontend.lean](Frontend.lean) |
| `interval::Interval::is_well_formed` | exec | `LeanVerus.Interval.wellFormedQ` | [Interval.lean](Interval.lean) |
| `interval::Interval::lemma_lower_ok_mono` | proof | `_private.CrvBlock4.SinceQueue.0.CrvBlock4.lower_at_mono` | [Frontend.lean](Frontend.lean) |
| `interval::Interval::lemma_upper_ok_anti` | proof | `_private.CrvBlock4.SinceQueue.0.CrvBlock4.upper_at_anti` | [Frontend.lean](Frontend.lean) |
| `interval::Interval::lower_ok` | exec | `CRV.lowerOkQ` | [Frontend.lean](Frontend.lean) |
| `interval::Interval::lower_ok_spec` | spec | `CRV.lowerOkQ` | [Frontend.lean](Frontend.lean) |
| `interval::Interval::unbounded` | exec | `LeanVerus.Interval.unboundedQ` | [Interval.lean](Interval.lean) |
| `interval::Interval::upper_ok` | exec | `CRV.upperOkQ` | [Frontend.lean](Frontend.lean) |
| `interval::Interval::upper_ok_spec` | spec | `CRV.upperOkQ` | [Frontend.lean](Frontend.lean) |
| `interval::Interval::well_formed_spec` | spec | `LeanVerus.Interval.wellFormedQ` | [Interval.lean](Interval.lean) |
| `interval::Interval::wf` | spec | `LeanVerus.Frontend.Representation.Interval.wf` | [Frontend.lean](Frontend.lean) |
| `interval::RightBound::wf` | spec | `LeanVerus.Frontend.Representation.RightBound.wf` | [Frontend.lean](Frontend.lean) |
| `lia_compiler::IntIndexedTrace::base_idx` | exec | `LeanVerus.Trace.Storage.baseIdx` | [Trace.lean](Trace.lean) |
| `lia_compiler::IntIndexedTrace::base_idx_spec` | spec | `LeanVerus.Trace.Storage.baseIdx` | [Trace.lean](Trace.lean) |
| `lia_compiler::IntIndexedTrace::global_idx` | exec | `LeanVerus.Trace.Storage.globalIdx` | [Trace.lean](Trace.lean) |
| `lia_compiler::IntIndexedTrace::is_wf` | exec | `LeanVerus.Trace.Storage.wfInt` | [Trace.lean](Trace.lean) |
| `lia_compiler::IntIndexedTrace::len` | exec | `LeanVerus.Trace.Storage.len` | [Trace.lean](Trace.lean) |
| `lia_compiler::IntIndexedTrace::slice_trace` | exec | `LeanVerus.Trace.Storage.slicePost` | [TraceWindows.lean](TraceWindows.lean) |
| `lia_compiler::IntIndexedTrace::snapshots` | exec | `LeanVerus.Trace.Storage.snapshots` | [Trace.lean](Trace.lean) |
| `lia_compiler::IntIndexedTrace::snapshots_spec` | spec | `LeanVerus.Trace.Storage.snapshots` | [Trace.lean](Trace.lean) |
| `lia_compiler::IntIndexedTrace::try_new` | exec | `LeanVerus.Trace.Storage.tryNewPost` | [TraceWindows.lean](TraceWindows.lean) |
| `lia_compiler::IntIndexedTrace::ts` | exec | `LeanVerus.Trace.Storage.times` | [Trace.lean](Trace.lean) |
| `lia_compiler::IntIndexedTrace::ts_spec` | spec | `LeanVerus.Trace.Storage.times` | [Trace.lean](Trace.lean) |
| `lia_compiler::IntIndexedTrace::wf` | spec | `LeanVerus.Trace.Storage.wfInt` | [Trace.lean](Trace.lean) |
| `lia_compiler::IntIndexedTrace::wf_spec` | spec | `LeanVerus.Trace.Storage.wfInt` | [Trace.lean](Trace.lean) |
| `lia_compiler::LiaCTRAPlan::body` | exec | `CRV.LiaCTRAPlan.body` | [Plans.lean](Plans.lean) |
| `lia_compiler::LiaCTRAPlan::body_spec` | spec | `CRV.LiaCTRAPlan.body` | [Plans.lean](Plans.lean) |
| `lia_compiler::LiaCTRAPlan::future` | exec | `CRV.LiaCTRAPlan.future` | [Plans.lean](Plans.lean) |
| `lia_compiler::LiaCTRAPlan::future_spec` | spec | `CRV.LiaCTRAPlan.future` | [Plans.lean](Plans.lean) |
| `lia_compiler::LiaCTRAPlan::past` | exec | `CRV.LiaCTRAPlan.past` | [Plans.lean](Plans.lean) |
| `lia_compiler::LiaCTRAPlan::past_spec` | spec | `CRV.LiaCTRAPlan.past` | [Plans.lean](Plans.lean) |
| `lia_compiler::LiaCTRAPlan::wf` | spec | `LeanVerus.Plans.Plan.wf` | [Plans.lean](Plans.lean) |
| `lia_compiler::int_trace_len_spec` | spec | `LeanVerus.Trace.Storage.len` | [Trace.lean](Trace.lean) |
| `lia_compiler::int_trace_wf_spec` | spec | `LeanVerus.Trace.Storage.wfInt` | [Trace.lean](Trace.lean) |
| `lia_rqc::LiaSplitBound::has_cut_spec` | spec | `CRV.LiaSplitBound.cutOf` | [LiaProofs.lean](LiaProofs.lean) |
| `lia_rqc::LiaSplitBound::holds_int_spec` | spec | `CRV.LiaSplitBound.holds` | [LiaArithmetic.lean](LiaArithmetic.lean) |
| `lia_rqc::build_lia_sample_points` | exec | `LeanVerus.LiaSamples.sample_contract` | [LiaSamples.lean](LiaSamples.lean) |
| `lia_rqc::ceil_div_pos` | exec | `CRV.ceilDivPos` | [LiaArithmetic.lean](LiaArithmetic.lean) |
| `lia_rqc::cmp_eval_int` | exec | `CRV.CmpOp.eval` | [Frontend.lean](Frontend.lean) |
| `lia_rqc::cmp_eval_int_spec` | spec | `CRV.CmpOp.eval` | [Frontend.lean](Frontend.lean) |
| `lia_rqc::contains_int_elem` | spec | `LeanVerus.LiaHelly.containsInt` | [LiaHellyContracts.lean](LiaHellyContracts.lean) |
| `lia_rqc::floor_div_pos` | exec | `CRV.floorDivPos` | [LiaArithmetic.lean](LiaArithmetic.lean) |
| `lia_rqc::lemma_ceil_div_pos_iff` | proof | `LeanVerus.LiaArithmetic.lemma_ceil_div_pos_iff` | [LiaArithmetic.lean](LiaArithmetic.lean) |
| `lia_rqc::lemma_cmp_neg_flip` | proof | `LeanVerus.LiaArithmetic.lemma_cmp_neg_flip` | [LiaArithmetic.lean](LiaArithmetic.lean) |
| `lia_rqc::lemma_exists_above_all` | proof | `LeanVerus.LiaProofs.lemma_exists_above_all` | [LiaProofs.lean](LiaProofs.lean) |
| `lia_rqc::lemma_exists_below_all` | proof | `LeanVerus.LiaProofs.lemma_exists_below_all` | [LiaProofs.lean](LiaProofs.lean) |
| `lia_rqc::lemma_floor_div_pos_iff` | proof | `LeanVerus.LiaArithmetic.lemma_floor_div_pos_iff` | [LiaArithmetic.lean](LiaArithmetic.lean) |
| `lia_rqc::lemma_int_interval_pigeonhole` | proof | `LeanVerus.LiaProofs.lemma_int_interval_pigeonhole` | [LiaProofs.lean](LiaProofs.lean) |
| `lia_rqc::lemma_pos_mul_eq_iff` | proof | `LeanVerus.LiaArithmetic.lemma_pos_mul_eq_iff` | [LiaArithmetic.lean](LiaArithmetic.lean) |
| `lia_rqc::lemma_seq_max_int_spec` | proof | `LeanVerus.LiaProofs.lemma_seq_max_int_spec` | [LiaProofs.lean](LiaProofs.lean) |
| `lia_rqc::lemma_seq_min_int_spec` | proof | `LeanVerus.LiaProofs.lemma_seq_min_int_spec` | [LiaProofs.lean](LiaProofs.lean) |
| `lia_rqc::lemma_seq_pigeonhole` | proof | `LeanVerus.LiaProofs.lemma_seq_pigeonhole` | [LiaProofs.lean](LiaProofs.lean) |
| `lia_rqc::lia_helly_decide` | exec | `CRV.liaHellyDecide_iff_exists` | [LiaHellyContracts.lean](LiaHellyContracts.lean) |
| `lia_rqc::lia_helly_decide_with_probe` | exec | `LeanVerus.LiaHelly.probeCondition_iff` | [LiaHellyContracts.lean](LiaHellyContracts.lean) |
| `lia_rqc::lia_helly_spec` | spec | `CRV.liaHellyDecide_iff_exists` | [LiaHellyContracts.lean](LiaHellyContracts.lean) |
| `lia_rqc::lia_sign_split_bound` | exec | `CRV.liaSignSplit_sound` | [LiaArithmetic.lean](LiaArithmetic.lean) |
| `lia_rqc::seq_max_int` | spec | `LeanVerus.LiaProofs.seq_max_int` | [LiaProofs.lean](LiaProofs.lean) |
| `lia_rqc::seq_min_int` | spec | `LeanVerus.LiaProofs.seq_min_int` | [LiaProofs.lean](LiaProofs.lean) |
| `lia_rqc::strictly_increasing_int_spec` | spec | `CRV.buildLiaSamples_strictMono` | [LiaSamples.lean](LiaSamples.lean) |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::body` | exec | `LeanVerus.Plans.Collapsed.body` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::body_spec` | spec | `LeanVerus.Plans.Collapsed.body` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::future` | exec | `LeanVerus.Plans.Collapsed.future` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::future_spec` | spec | `LeanVerus.Plans.Collapsed.future` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::min_env_len` | exec | `LeanVerus.Plans.Collapsed.minEnvLen` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::min_env_len_spec` | spec | `LeanVerus.Plans.Collapsed.minEnvLen` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::past` | exec | `LeanVerus.Plans.Collapsed.past` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::past_spec` | spec | `LeanVerus.Plans.Collapsed.past` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::plan` | exec | `LeanVerus.Plans.Collapsed.plan` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::plan_spec` | spec | `LeanVerus.Plans.Collapsed.plan` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::requires_times_in_data_domain` | exec | `LeanVerus.Plans.Collapsed.needsTimesInDomain` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::requires_times_in_data_domain_spec` | spec | `LeanVerus.Plans.Collapsed.needsTimesInDomain` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::sep_tp` | exec | `LeanVerus.Plans.Collapsed.sepTp` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::sep_tp_spec` | spec | `LeanVerus.Plans.Collapsed.sepTp` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::LiaPhillyCollapsedPlan::wf` | spec | `LeanVerus.Plans.Collapsed.wfLia` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::checked_lcm_u128_spec` | spec | `LeanVerus.LiaPhilly.least_multiple` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |
| `lia_rqc_philly::has_no_bound_ex_z_tp_spec` | spec | `CRV.IntFormula.NoBoundExZTp` | [LiaStructure.lean](LiaStructure.lean) |
| `lia_rqc_philly::int_event_times_in_snapshot_spec` | spec | `LeanVerus.Trace.Storage.eventTimes` | [TraceMembership.lean](TraceMembership.lean) |
| `lia_rqc_philly::int_poly_is_constant` | spec | `CRV.intPolyConstant` | [LiaStructure.lean](LiaStructure.lean) |
| `lia_rqc_philly::int_poly_linear_in` | spec | `CRV.IntPoly.LinearIn` | [LiaStructure.lean](LiaStructure.lean) |
| `lia_rqc_philly::int_poly_no_var_in` | spec | `CRV.IntPoly.NoVarIn` | [LiaStructure.lean](LiaStructure.lean) |
| `lia_rqc_philly::int_times_in_data_domain_spec` | spec | `LeanVerus.Trace.Storage.timesInDataDomain` | [TraceMembership.lean](TraceMembership.lean) |
| `lia_rqc_philly::int_trace_active_domain_contains_spec` | spec | `LeanVerus.Trace.Storage.containsAny` | [TraceMembership.lean](TraceMembership.lean) |
| `lia_rqc_philly::is_ex_z_index` | spec | `LeanVerus.LiaStructure.maskLookup` | [LiaStructure.lean](LiaStructure.lean) |
| `lia_rqc_philly::is_linear_in_ex_z_spec` | spec | `CRV.IntFormula.LinearInExZ` | [LiaStructure.lean](LiaStructure.lean) |
| `lia_rqc_philly::is_no_ex_z_spec` | spec | `CRV.IntFormula.NoExZ` | [LiaStructure.lean](LiaStructure.lean) |
| `lia_rqc_philly::lemma_int_event_times_in_snapshot_implies_times_in_data_domain` | proof | `LeanVerus.Trace.Storage.eventTimes_implies` | [TraceMembership.lean](TraceMembership.lean) |
| `lia_rqc_philly::lemma_int_event_times_in_snapshot_slice` | proof | `LeanVerus.Trace.Storage.eventTimes_slice` | [TraceMembership.lean](TraceMembership.lean) |
| `lia_rqc_philly::lemma_period_multiple_mod_invariant` | proof | `LeanVerus.LiaPhilly.lemma_period_multiple_mod_invariant` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |
| `lia_rqc_philly::lemma_scaled_cmp_neg` | proof | `LeanVerus.LiaPhilly.lemma_scaled_cmp_neg` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |
| `lia_rqc_philly::lemma_scaled_cmp_pos` | proof | `LeanVerus.LiaPhilly.lemma_scaled_cmp_pos` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |
| `lia_rqc_philly::lemma_scaled_cmp_unit_reconstruct` | proof | `LeanVerus.LiaPhilly.lemma_scaled_cmp_unit_reconstruct` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |
| `lia_rqc_philly::lemma_scaled_congr_unit_reconstruct` | proof | `LeanVerus.LiaPhilly.lemma_scaled_congr_unit_reconstruct` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |
| `lia_rqc_philly::lemma_unit_cut_order_invariant` | proof | `LeanVerus.LiaPhilly.lemma_unit_cut_order_invariant` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |
| `lia_rqc_philly::lia_philly_plan_wf_spec` | spec | `LeanVerus.Plans.Collapsed.wfLia` | [Plans.lean](Plans.lean) |
| `lia_rqc_philly::lia_query_no_project_spec` | spec | `LeanVerus.LiaStructure.affineNoProject` | [LiaStructure.lean](LiaStructure.lean) |
| `lia_rqc_philly::lia_query_project_free` | spec | `CRV.LiaQueryPlan.NoProject` | [LiaStructure.lean](LiaStructure.lean) |
| `lia_rqc_philly::linear_in_ex_z_view` | spec | `CRV.IntFormula.LinearInExZAux` | [LiaStructure.lean](LiaStructure.lean) |
| `lia_rqc_philly::no_bound_ex_z_tp_view` | spec | `CRV.IntFormula.NoBoundExZTpAux` | [LiaStructure.lean](LiaStructure.lean) |
| `lia_rqc_philly::no_ex_z_view` | spec | `CRV.IntFormula.NoExZ` | [LiaStructure.lean](LiaStructure.lean) |
| `lia_rqc_philly::period_within_budget_spec` | spec | `LeanVerus.LiaPhilly.period_within_budget` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |
| `lia_rqc_philly::positive_common_multiple` | spec | `LeanVerus.LiaPhilly.positive_common_multiple` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |
| `lia_rqc_philly::scaled_cmp_flip_spec` | spec | `LeanVerus.LiaPhilly.scaled_cmp_flip_spec` | [LiaPhillyProofs.lean](LiaPhillyProofs.lean) |
| `lra_rqc_philly::LraPhillyCollapsedPlan::body` | exec | `LeanVerus.Plans.Collapsed.body` | [Plans.lean](Plans.lean) |
| `lra_rqc_philly::LraPhillyCollapsedPlan::body_spec` | spec | `LeanVerus.Plans.Collapsed.body` | [Plans.lean](Plans.lean) |
| `lra_rqc_philly::LraPhillyCollapsedPlan::future` | exec | `LeanVerus.Plans.Collapsed.future` | [Plans.lean](Plans.lean) |
| `lra_rqc_philly::LraPhillyCollapsedPlan::future_spec` | spec | `LeanVerus.Plans.Collapsed.future` | [Plans.lean](Plans.lean) |
| `lra_rqc_philly::LraPhillyCollapsedPlan::min_env_len` | exec | `LeanVerus.Plans.Collapsed.minEnvLen` | [Plans.lean](Plans.lean) |
| `lra_rqc_philly::LraPhillyCollapsedPlan::min_env_len_spec` | spec | `LeanVerus.Plans.Collapsed.minEnvLen` | [Plans.lean](Plans.lean) |
| `lra_rqc_philly::LraPhillyCollapsedPlan::past` | exec | `LeanVerus.Plans.Collapsed.past` | [Plans.lean](Plans.lean) |
| `lra_rqc_philly::LraPhillyCollapsedPlan::past_spec` | spec | `LeanVerus.Plans.Collapsed.past` | [Plans.lean](Plans.lean) |
| `lra_rqc_philly::LraPhillyCollapsedPlan::plan` | exec | `LeanVerus.Plans.Collapsed.plan` | [Plans.lean](Plans.lean) |
| `lra_rqc_philly::LraPhillyCollapsedPlan::plan_spec` | spec | `LeanVerus.Plans.Collapsed.plan` | [Plans.lean](Plans.lean) |
| `lra_rqc_philly::LraPhillyCollapsedPlan::requires_times_in_data_domain` | exec | `LeanVerus.Plans.Collapsed.needsTimesInDomain` | [Plans.lean](Plans.lean) |
| `lra_rqc_philly::LraPhillyCollapsedPlan::requires_times_in_data_domain_spec` | spec | `LeanVerus.Plans.Collapsed.needsTimesInDomain` | [Plans.lean](Plans.lean) |
| `lra_rqc_philly::LraPhillyCollapsedPlan::sep_tp` | exec | `LeanVerus.Plans.Collapsed.sepTp` | [Plans.lean](Plans.lean) |
| `lra_rqc_philly::LraPhillyCollapsedPlan::sep_tp_spec` | spec | `LeanVerus.Plans.Collapsed.sepTp` | [Plans.lean](Plans.lean) |
| `lra_rqc_philly::core_formula_all_wf_spec` | spec | `CRV.wellFormedQ` | [LraViews.lean](LraViews.lean) |
| `lra_rqc_philly::core_formula_bounded_horizon_spec` | spec | `LeanVerus.LraViews.boundedHorizon` | [LraViews.lean](LraViews.lean) |
| `lra_rqc_philly::core_formula_guarded_adom_spec` | spec | `CRV.guardedAdomQ_iff` | [LraSeparation.lean](LraSeparation.lean) |
| `lra_rqc_philly::eval_after_cmp` | exec | `CRV.lraVSubstAfterAtom` | [Finite.lean](Finite.lean) |
| `lra_rqc_philly::eval_exact_cmp` | exec | `CRV.mkArithAtom` | [Finite.lean](Finite.lean) |
| `lra_rqc_philly::eval_lra_philly_plan_spec` | spec | `LeanVerus.LraRuntime.evalProjection` | [LraRuntime.lean](LraRuntime.lean) |
| `lra_rqc_philly::eval_neg_inf_cmp` | exec | `CRV.lraVSubstNegInfAtom` | [Finite.lean](Finite.lean) |
| `lra_rqc_philly::has_linear_ex_r_targets_spec` | spec | `CRV.hasLinearExRTargets` | [LraAffine.lean](LraAffine.lean) |
| `lra_rqc_philly::has_no_bound_real_lra_tp_spec` | spec | `CRV.noBoundRealLraTp` | [LraViews.lean](LraViews.lean) |
| `lra_rqc_philly::is_no_ex_r_spec` | spec | `CRV.lraNoExR` | [LraViews.lean](LraViews.lean) |
| `lra_rqc_philly::lemma_event_times_in_snapshot_implies_times_in_data_domain` | proof | `LeanVerus.Trace.Storage.eventTimes_implies` | [TraceMembership.lean](TraceMembership.lean) |
| `lra_rqc_philly::lemma_event_times_in_snapshot_slice` | proof | `LeanVerus.Trace.Storage.eventTimes_slice_and_domain` | [TraceMembership.lean](TraceMembership.lean) |
| `lra_rqc_philly::lemma_lra_collapse_no_ex_r` | proof | `CRV.rqcCollapseLraPhilly_noExR` | [LraStructure.lean](LraStructure.lean) |
| `lra_rqc_philly::lemma_lra_virtual_after_sound` | proof | `LeanVerus.Finite.lraAfter_sound` | [Finite.lean](Finite.lean) |
| `lra_rqc_philly::lemma_lra_virtual_exact_sound` | proof | `LeanVerus.Finite.lraExact_sound` | [Finite.lean](Finite.lean) |
| `lra_rqc_philly::lemma_lra_virtual_neg_inf_sound` | proof | `LeanVerus.Finite.lraNegInf_sound` | [Finite.lean](Finite.lean) |
| `lra_rqc_philly::lra_bind_active_slots` | spec | `CRV.lraBindActiveSlots` | [LraCandidates.lean](LraCandidates.lean) |
| `lra_rqc_philly::lra_binds_where` | spec | `CRV.bindsWhere` | [LraSeparation.lean](LraSeparation.lean) |
| `lra_rqc_philly::lra_collapse_formula` | spec | `CRV.rqcCollapseLraPhilly` | [LraStructure.lean](LraStructure.lean) |
| `lra_rqc_philly::lra_collapse_indices_fit` | spec | `LeanVerus.LraCollapseIndices.collapseIndicesFit` | [LraCollapseIndices.lean](LraCollapseIndices.lean) |
| `lra_rqc_philly::lra_collapse_sound_spec` | spec | `LeanVerus.LraRuntime.collapseSound` | [LraRuntime.lean](LraRuntime.lean) |
| `lra_rqc_philly::lra_collect_templates` | spec | `CRV.collectLraTemplates` | [LraTemplates.lean](LraTemplates.lean) |
| `lra_rqc_philly::lra_compile_affine` | spec | `CRV.compileAffineExpr` | [LraAffine.lean](LraAffine.lean) |
| `lra_rqc_philly::lra_compile_body` | spec | `CRV.compileBody` | [LraAffine.lean](LraAffine.lean) |
| `lra_rqc_philly::lra_conj` | spec | `LeanVerus.LraSeparation.conjQ` | [LraSeparation.lean](LraSeparation.lean) |
| `lra_rqc_philly::lra_disjoin` | spec | `CRV.lraDisjoinCore` | [LraSubstitution.lean](LraSubstitution.lean) |
| `lra_rqc_philly::lra_elim_one_ex_r` | spec | `CRV.elimOneExR_philly` | [LraCandidates.lean](LraCandidates.lean) |
| `lra_rqc_philly::lra_eq_vars` | spec | `LeanVerus.LraSeparation.eqVarsQ` | [LraSeparation.lean](LraSeparation.lean) |
| `lra_rqc_philly::lra_event_times_in_snapshot_spec` | spec | `LeanVerus.Trace.Storage.eventTimes` | [TraceMembership.lean](TraceMembership.lean) |
| `lra_rqc_philly::lra_ex_adom` | spec | `LeanVerus.LraSeparation.exAdomQ` | [LraSeparation.lean](LraSeparation.lean) |
| `lra_rqc_philly::lra_extract_linear_atom` | spec | `CRV.extractLinearTargetAtom` | [LraAffine.lean](LraAffine.lean) |
| `lra_rqc_philly::lra_extract_linear_poly` | spec | `CRV.extractLinearPoly` | [LraAffine.lean](LraAffine.lean) |
| `lra_rqc_philly::lra_formula_guarded_adom` | spec | `CRV.guardedAdomQ` | [LraSeparation.lean](LraSeparation.lean) |
| `lra_rqc_philly::lra_formula_horizon` | spec | `CRV.horizon` | [LraStructure.lean](LraStructure.lean) |
| `lra_rqc_philly::lra_formula_indices_fit` | spec | `LeanVerus.LraViews.formulaIndicesFit` | [LraViews.lean](LraViews.lean) |
| `lra_rqc_philly::lra_formula_linear_at` | spec | `CRV.isLinearTargetFormula` | [LraAffine.lean](LraAffine.lean) |
| `lra_rqc_philly::lra_formula_no_ex_r` | spec | `CRV.lraNoExR` | [LraStructure.lean](LraStructure.lean) |
| `lra_rqc_philly::lra_formula_wf` | spec | `CRV.wellFormedQ` | [LraViews.lean](LraViews.lean) |
| `lra_rqc_philly::lra_horizon_add` | spec | `CRV.Horizon.add` | [LraStructure.lean](LraStructure.lean) |
| `lra_rqc_philly::lra_horizon_max` | spec | `CRV.Horizon.max` | [LraStructure.lean](LraStructure.lean) |
| `lra_rqc_philly::lra_lift_target` | spec | `LeanVerus.LraSubstitution.liftIndex` | [LraSubstitution.lean](LraSubstitution.lean) |
| `lra_rqc_philly::lra_no_bound_real_tp` | spec | `CRV.noBoundRealLraTpAux` | [LraStructure.lean](LraStructure.lean) |
| `lra_rqc_philly::lra_philly_compiled_spec` | spec | `LeanVerus.LraRuntime.compiled` | [LraRuntime.lean](LraRuntime.lean) |
| `lra_rqc_philly::lra_philly_eval_error_spec` | spec | `LeanVerus.LraRuntime.evalError` | [LraRuntime.lean](LraRuntime.lean) |
| `lra_rqc_philly::lra_philly_eval_sound_spec` | spec | `LeanVerus.LraRuntime.evalSound` | [LraRuntime.lean](LraRuntime.lean) |
| `lra_rqc_philly::lra_philly_input_error_spec` | spec | `LeanVerus.LraRuntime.inputError` | [LraRuntime.lean](LraRuntime.lean) |
| `lra_rqc_philly::lra_philly_plan_wf_spec` | spec | `LeanVerus.Plans.Collapsed.wfLra` | [Plans.lean](Plans.lean) |
| `lra_rqc_philly::lra_poly_constant` | spec | `CRV.polyConstant` | [LraStructure.lean](LraStructure.lean) |
| `lra_rqc_philly::lra_poly_indices_fit` | spec | `LeanVerus.LraViews.polyIndicesFit` | [LraViews.lean](LraViews.lean) |
| `lra_rqc_philly::lra_poly_no_target` | spec | `CRV.lraPolyNoTarget` | [LraSubstitution.lean](LraSubstitution.lean) |
| `lra_rqc_philly::lra_poly_wf` | spec | `LeanVerus.LraViews.polyWf` | [LraViews.lean](LraViews.lean) |
| `lra_rqc_philly::lra_rat_value` | spec | `LeanVerus.LraAffine.ratValue` | [LraAffine.lean](LraAffine.lean) |
| `lra_rqc_philly::lra_rename_poly` | spec | `RV.Poly.rename` | [LraSubstitution.lean](LraSubstitution.lean) |
| `lra_rqc_philly::lra_separate_db` | spec | `CRV.separateLraDBWith` | [LraSeparation.lean](LraSeparation.lean) |
| `lra_rqc_philly::lra_separate_rel` | spec | `CRV.separateLraRelGo` | [LraSeparation.lean](LraSeparation.lean) |
| `lra_rqc_philly::lra_subst_unit` | spec | `LeanVerus.LraSubstitution.substUnit` | [LraSubstitution.lean](LraSubstitution.lean) |
| `lra_rqc_philly::lra_subst_virtual_point` | spec | `CRV.substLraVirtualPt` | [LraVirtual.lean](LraVirtual.lean) |
| `lra_rqc_philly::lra_template_candidate` | spec | `CRV.lraCandidatesCore` | [LraCandidates.lean](LraCandidates.lean) |
| `lra_rqc_philly::lra_times_in_data_domain_spec` | spec | `LeanVerus.Trace.Storage.timesInDataDomain` | [TraceMembership.lean](TraceMembership.lean) |
| `lra_rqc_philly::lra_truth_formula` | spec | `LeanVerus.LraSeparation.truthQ` | [LraSeparation.lean](LraSeparation.lean) |
| `lra_rqc_philly::lra_upper_span` | spec | `CRV.upperSpan` | [LraStructure.lean](LraStructure.lean) |
| `lra_rqc_philly::lra_virtual_after_cmp` | spec | `CRV.lraVSubstAfterAtom` | [Finite.lean](Finite.lean) |
| `lra_rqc_philly::lra_virtual_exact_cmp` | spec | `CRV.mkArithAtom` | [Finite.lean](Finite.lean) |
| `lra_rqc_philly::lra_virtual_neg_inf_cmp` | spec | `CRV.lraVSubstNegInfAtom` | [Finite.lean](Finite.lean) |
| `lra_rqc_philly::rqc_collapse_lra_philly_spec` | spec | `CRV.rqcCollapseLraPhilly` | [LraViews.lean](LraViews.lean) |
| `nra_compiler::NraCTRAPlan::body` | exec | `CRV.NraCTRAPlan.body` | [Plans.lean](Plans.lean) |
| `nra_compiler::NraCTRAPlan::body_spec` | spec | `CRV.NraCTRAPlan.body` | [Plans.lean](Plans.lean) |
| `nra_compiler::NraCTRAPlan::future` | exec | `CRV.NraCTRAPlan.future` | [Plans.lean](Plans.lean) |
| `nra_compiler::NraCTRAPlan::future_spec` | spec | `CRV.NraCTRAPlan.future` | [Plans.lean](Plans.lean) |
| `nra_compiler::NraCTRAPlan::past` | exec | `CRV.NraCTRAPlan.past` | [Plans.lean](Plans.lean) |
| `nra_compiler::NraCTRAPlan::past_spec` | spec | `CRV.NraCTRAPlan.past` | [Plans.lean](Plans.lean) |
| `nra_compiler::NraCTRAPlan::wf` | spec | `LeanVerus.Plans.Plan.wf` | [Plans.lean](Plans.lean) |
| `nra_interval_filter::and3` | exec | `CRV.IntervalBool3.and` | [Finite.lean](Finite.lean) |
| `nra_interval_filter::and3_spec` | spec | `CRV.IntervalBool3.and` | [Finite.lean](Finite.lean) |
| `nra_interval_filter::filter_verdict_sound_spec` | spec | `LeanVerus.FiniteFallback.verdictSound` | [FiniteFallback.lean](FiniteFallback.lean) |
| `nra_interval_filter::grid_intervals_wf_spec` | spec | `LeanVerus.CoreRepresentation.gridWf` | [Representation.lean](Representation.lean) |
| `nra_interval_filter::info_le3_spec` | spec | `LeanVerus.Finite.kleeneInfoLe` | [Finite.lean](Finite.lean) |
| `nra_interval_filter::kleene3_consistent_spec` | spec | `LeanVerus.Finite.kleeneConsistent` | [Finite.lean](Finite.lean) |
| `nra_interval_filter::lemma_and3_monotone` | proof | `LeanVerus.Finite.kleene_and_monotone` | [Finite.lean](Finite.lean) |
| `nra_interval_filter::lemma_and3_sound` | proof | `LeanVerus.Finite.kleene_and_sound` | [Finite.lean](Finite.lean) |
| `nra_interval_filter::lemma_filter_sound_fallback_eq_decide` | proof | `LeanVerus.FiniteFallback.resolve_sound` | [FiniteFallback.lean](FiniteFallback.lean) |
| `nra_interval_filter::lemma_not3_monotone` | proof | `LeanVerus.Finite.kleene_neg_monotone` | [Finite.lean](Finite.lean) |
| `nra_interval_filter::lemma_not3_sound` | proof | `LeanVerus.Finite.kleene_neg_sound` | [Finite.lean](Finite.lean) |
| `nra_interval_filter::lemma_or3_monotone` | proof | `LeanVerus.Finite.kleene_or_monotone` | [Finite.lean](Finite.lean) |
| `nra_interval_filter::lemma_or3_sound` | proof | `LeanVerus.Finite.kleene_or_sound` | [Finite.lean](Finite.lean) |
| `nra_interval_filter::not3` | exec | `CRV.IntervalBool3.neg` | [Finite.lean](Finite.lean) |
| `nra_interval_filter::not3_spec` | spec | `CRV.IntervalBool3.neg` | [Finite.lean](Finite.lean) |
| `nra_interval_filter::or3` | exec | `CRV.IntervalBool3.or` | [Finite.lean](Finite.lean) |
| `nra_interval_filter::or3_spec` | spec | `CRV.IntervalBool3.or` | [Finite.lean](Finite.lean) |
| `nra_interval_filter::resolve_nra_batch_with_fallback` | exec | `LeanVerus.FiniteFallback.resolveBatch_sound` | [FiniteFallback.lean](FiniteFallback.lean) |
| `nra_interval_filter::resolve_nra_filter_with_fallback` | exec | `LeanVerus.FiniteFallback.resolve_sound` | [FiniteFallback.lean](FiniteFallback.lean) |
| `nra_interval_filter::tail_sign_implies_exists_spec` | spec | `LeanVerus.CoreRepresentation.tailSign_implies_decide` | [Representation.lean](Representation.lean) |
| `nra_rqc::Sign3::from_rat` | exec | `CRV.Sign3.ofRat` | [Finite.lean](Finite.lean) |
| `nra_rqc::Sign3::mul_sign` | exec | `CRV.Sign3.mul` | [Finite.lean](Finite.lean) |
| `nra_rqc::Sign3::neg_sign` | exec | `LeanVerus.Finite.negateSign` | [Finite.lean](Finite.lean) |
| `nra_rqc::Sign3::pow_sign` | exec | `CRV.Sign3.pow` | [Finite.lean](Finite.lean) |
| `nra_rqc::cmp_holds_sign` | exec | `CRV.CmpOp.holdsSign` | [Finite.lean](Finite.lean) |
| `nra_rqc::cmp_holds_sign_spec` | spec | `CRV.CmpOp.holdsSign` | [Finite.lean](Finite.lean) |
| `nra_rqc::hormander_interval_split` | exec | `LeanVerus.Finite.hormanderSplit` | [Finite.lean](Finite.lean) |
| `nra_rqc::hormander_interval_split_spec` | spec | `LeanVerus.Finite.hormanderSplit` | [Finite.lean](Finite.lean) |
| `nra_rqc::lemma_cmp_holds_sign_iff` | proof | `LeanVerus.Finite.holdsSign_iff_rat` | [Finite.lean](Finite.lean) |
| `nra_rqc::lemma_hormander_interval_split_sound` | proof | `LeanVerus.Finite.hormanderSplit_sound` | [Finite.lean](Finite.lean) |
| `nra_rqc::lemma_mul_sign_assoc` | proof | `CRV.Sign3.mul_assoc` | [Finite.lean](Finite.lean) |
| `nra_rqc::lemma_mul_sign_comm` | proof | `CRV.Sign3.mul_comm` | [Finite.lean](Finite.lean) |
| `nra_rqc::lemma_mul_sign_self_nonzero` | proof | `CRV.Sign3.mul_self_of_ne_zero` | [Finite.lean](Finite.lean) |
| `nra_rqc::lemma_pow_sign_nonzero` | proof | `CRV.Sign3.pow_ne_zero` | [Finite.lean](Finite.lean) |
| `nra_rqc::lemma_pow_sign_parity` | proof | `LeanVerus.Finite.signPower_parity` | [Finite.lean](Finite.lean) |
| `nra_rqc::lemma_sign_of_rat_mul` | proof | `LeanVerus.Finite.signOfRatMul` | [Finite.lean](Finite.lean) |
| `nra_rqc::lemma_sign_of_rat_neg` | proof | `LeanVerus.Finite.signOfRatNeg` | [Finite.lean](Finite.lean) |
| `nra_rqc::mul_sign_spec` | spec | `CRV.Sign3.mul` | [Finite.lean](Finite.lean) |
| `nra_rqc::neg_sign_spec` | spec | `LeanVerus.Finite.negateSign` | [Finite.lean](Finite.lean) |
| `nra_rqc::pow_sign_spec` | spec | `CRV.Sign3.pow` | [Finite.lean](Finite.lean) |
| `nra_rqc::sign_of_rat_spec` | spec | `CRV.Sign3.ofRat` | [Finite.lean](Finite.lean) |
| `num::ExactRat::add` | external | `LeanVerus.Numeric.rat_add` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::div_checked` | external | `LeanVerus.Numeric.rat_div_ok_iff` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::eq_rat` | external | `LeanVerus.Numeric.rat_eq` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::from_i128` | exec | `LeanVerus.Numeric.rat_of_int` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::from_i64` | exec | `LeanVerus.Numeric.rat_of_int` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::is_positive` | external | `LeanVerus.Numeric.rat_is_positive` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::is_zero` | external | `LeanVerus.Numeric.rat_is_zero` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::le_rat` | external | `LeanVerus.Numeric.rat_le` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::lemma_rat_add_congr` | proof | `LeanVerus.Numeric.lemma_rat_add_congr` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::lemma_rat_eq_trans` | proof | `LeanVerus.Numeric.lemma_rat_eq_trans` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::lemma_rat_le_lt_trans` | proof | `LeanVerus.Numeric.lemma_rat_le_lt_trans` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::lemma_rat_le_trans` | proof | `LeanVerus.Numeric.lemma_rat_le_trans` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::lemma_rat_lt_add_one` | proof | `LeanVerus.Numeric.lemma_rat_lt_add_one` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::lemma_rat_lt_le_trans` | proof | `LeanVerus.Numeric.lemma_rat_lt_le_trans` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::lemma_rat_lt_trans` | proof | `LeanVerus.Numeric.lemma_rat_lt_trans` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::lemma_rat_mid_between` | proof | `LeanVerus.Numeric.lemma_rat_mid_between` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::lemma_rat_mid_eq` | proof | `LeanVerus.Numeric.lemma_rat_mid_eq` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::lemma_rat_mul_congr` | proof | `LeanVerus.Numeric.lemma_rat_mul_congr` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::lemma_rat_order_total` | proof | `LeanVerus.Numeric.lemma_rat_order_total` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::lemma_rat_sub_one_lt` | proof | `LeanVerus.Numeric.lemma_rat_sub_one_lt` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::lt_rat` | external | `LeanVerus.Numeric.rat_lt` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::midpoint` | exec | `LeanVerus.Numeric.rat_mid` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::mul` | external | `LeanVerus.Numeric.rat_mul` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::neg` | external | `LeanVerus.Numeric.rat_neg` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::new` | external | `LeanVerus.Numeric.rat_new_pos_iff` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::one` | exec | `LeanVerus.Numeric.rat_one` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::sub` | external | `LeanVerus.Numeric.rat_sub` | [Numeric.lean](Numeric.lean) |
| `num::ExactRat::view_rat` | spec | `LeanVerus.CoreRepresentation.ExactRat.viewRat` | [Representation.lean](Representation.lean) |
| `num::ExactRat::wf` | spec | `LeanVerus.CoreRepresentation.ExactRat.wf` | [Representation.lean](Representation.lean) |
| `num::ExactRat::zero` | exec | `LeanVerus.Numeric.rat_zero` | [Numeric.lean](Numeric.lean) |
| `num::rat_add` | spec | `LeanVerus.Numeric.rat_add` | [Numeric.lean](Numeric.lean) |
| `num::rat_eq` | spec | `LeanVerus.Numeric.rat_eq` | [Numeric.lean](Numeric.lean) |
| `num::rat_le` | spec | `LeanVerus.Numeric.rat_le` | [Numeric.lean](Numeric.lean) |
| `num::rat_lt` | spec | `LeanVerus.Numeric.rat_lt` | [Numeric.lean](Numeric.lean) |
| `num::rat_mid` | spec | `LeanVerus.Numeric.rat_mid` | [Numeric.lean](Numeric.lean) |
| `num::rat_mul` | spec | `LeanVerus.Numeric.rat_mul` | [Numeric.lean](Numeric.lean) |
| `num::rat_neg` | spec | `LeanVerus.Numeric.rat_neg` | [Numeric.lean](Numeric.lean) |
| `num::rat_sub` | spec | `LeanVerus.Numeric.rat_sub` | [Numeric.lean](Numeric.lean) |
| `num::rat_wf` | spec | `LeanVerus.Numeric.rat_wf` | [Numeric.lean](Numeric.lean) |
| `num::rat_zero` | spec | `LeanVerus.Numeric.rat_zero` | [Numeric.lean](Numeric.lean) |
| `rqc::CmpOp::eval_rat` | exec | `CRV.CmpOp.eval` | [Frontend.lean](Frontend.lean) |
| `rqc::CmpOp::eval_rat_spec` | spec | `CRV.CmpOp.eval` | [Frontend.lean](Frontend.lean) |
| `rqc::CmpOp::rev` | exec | `CRV.CmpOp.rev` | [Frontend.lean](Frontend.lean) |
| `rqc::CmpOp::rev_spec` | spec | `CRV.CmpOp.rev` | [Frontend.lean](Frontend.lean) |
| `rqc::ConjBounds::combine` | exec | `CRV.ConjBounds.combine` | [RqcExtras.lean](RqcExtras.lean) |
| `rqc::ConjBounds::empty_true` | exec | `LeanVerus.RqcExtras.emptyConjQ` | [RqcExtras.lean](RqcExtras.lean) |
| `rqc::ConjBounds::push_sign_split` | exec | `LeanVerus.RqcExtras.pushConjQ` | [RqcExtras.lean](RqcExtras.lean) |
| `rqc::LinearAtom1D::eval_rat` | exec | `CRV.LinearAtom1D.eval` | [RqcExtras.lean](RqcExtras.lean) |
| `rqc::LinearAtom1D::root` | exec | `CRV.LinearAtom1D.root` | [RqcExtras.lean](RqcExtras.lean) |
| `rqc::LinearAtom1D::wf` | spec | `LeanVerus.Frontend.Representation.LinearAtom.wf` | [Frontend.lean](Frontend.lean) |
| `rqc::LowerBound::clone_bound` | exec | `id` | [RqcExtras.lean](RqcExtras.lean) |
| `rqc::LowerBound::le_bound` | exec | `LeanVerus.Frontend.lowerLeQ` | [Frontend.lean](Frontend.lean) |
| `rqc::LowerBound::le_spec` | spec | `LeanVerus.Frontend.lowerLeQ` | [Frontend.lean](Frontend.lean) |
| `rqc::LowerBound::max_bound` | exec | `LeanVerus.Frontend.maxLowerQ` | [Frontend.lean](Frontend.lean) |
| `rqc::LowerBound::satisfies_spec` | spec | `CRV.LowerBound.satisfies` | [Frontend.lean](Frontend.lean) |
| `rqc::LowerBound::wf` | spec | `LeanVerus.Frontend.Representation.LowerBound.wf` | [Frontend.lean](Frontend.lean) |
| `rqc::SignSplitBound::holds_rat_spec` | spec | `LeanVerus.Frontend.Representation.signSplitHoldsQ` | [Frontend.lean](Frontend.lean) |
| `rqc::SignSplitBound::wf` | spec | `LeanVerus.Frontend.Representation.SignSplitBound.wf` | [Frontend.lean](Frontend.lean) |
| `rqc::UpperBound::clone_bound` | exec | `id` | [RqcExtras.lean](RqcExtras.lean) |
| `rqc::UpperBound::le_bound` | exec | `LeanVerus.Frontend.upperLeQ` | [Frontend.lean](Frontend.lean) |
| `rqc::UpperBound::le_spec` | spec | `LeanVerus.Frontend.upperLeQ` | [Frontend.lean](Frontend.lean) |
| `rqc::UpperBound::min_bound` | exec | `LeanVerus.Frontend.minUpperQ` | [Frontend.lean](Frontend.lean) |
| `rqc::UpperBound::satisfies_spec` | spec | `CRV.UpperBound.satisfies` | [Frontend.lean](Frontend.lean) |
| `rqc::UpperBound::wf` | spec | `LeanVerus.Frontend.Representation.UpperBound.wf` | [Frontend.lean](Frontend.lean) |
| `rqc::build_sample_points` | exec | `LeanVerus.RqcExtras.sampleOutputFacts` | [RqcExtras.lean](RqcExtras.lean) |
| `rqc::contains_rat_elem` | spec | `LeanVerus.Frontend.containsRatElemQ` | [Frontend.lean](Frontend.lean) |
| `rqc::fold_max_lower_spec` | spec | `LeanVerus.RqcExtras.foldLowerQ` | [RqcExtras.lean](RqcExtras.lean) |
| `rqc::fold_min_upper_spec` | spec | `LeanVerus.RqcExtras.foldUpperQ` | [RqcExtras.lean](RqcExtras.lean) |
| `rqc::helly_decide` | exec | `LeanVerus.RqcExtras.hellySpecQ` | [RqcExtras.lean](RqcExtras.lean) |
| `rqc::helly_decide_bounds` | exec | `LeanVerus.Frontend.hellyDecisionQ` | [Frontend.lean](Frontend.lean) |
| `rqc::helly_decide_bounds_spec` | spec | `LeanVerus.Frontend.hellyDecisionQ` | [Frontend.lean](Frontend.lean) |
| `rqc::helly_spec` | spec | `LeanVerus.RqcExtras.hellySpecQ` | [RqcExtras.lean](RqcExtras.lean) |
| `rqc::is_closed_singleton_spec` | spec | `LeanVerus.Frontend.closedSingletonQ` | [Frontend.lean](Frontend.lean) |
| `rqc::lemma_le_lower_trans` | proof | `LeanVerus.Frontend.lowerLeQ_trans` | [Frontend.lean](Frontend.lean) |
| `rqc::lemma_le_upper_trans` | proof | `LeanVerus.Frontend.upperLeQ_trans` | [Frontend.lean](Frontend.lean) |
| `rqc::sign_split_bound` | exec | `CRV.signSplitBoundQ` | [Frontend.lean](Frontend.lean) |
| `rqc::sign_split_bound_spec` | spec | `CRV.signSplitBoundQ` | [Frontend.lean](Frontend.lean) |
| `rqc::strictly_increasing_spec` | spec | `List.Pairwise` | [RqcExtras.lean](RqcExtras.lean) |
| `trace::IndexedTrace::base_idx` | exec | `LeanVerus.Trace.Storage.baseIdx` | [Trace.lean](Trace.lean) |
| `trace::IndexedTrace::base_idx_spec` | spec | `LeanVerus.Trace.Storage.baseIdx` | [Trace.lean](Trace.lean) |
| `trace::IndexedTrace::global_idx` | exec | `LeanVerus.Trace.Storage.globalIdx` | [Trace.lean](Trace.lean) |
| `trace::IndexedTrace::is_strict_mono` | exec | `LeanVerus.Trace.strictMonoTimes` | [Trace.lean](Trace.lean) |
| `trace::IndexedTrace::is_wf` | exec | `LeanVerus.Trace.Storage.wfRat` | [Trace.lean](Trace.lean) |
| `trace::IndexedTrace::slice_trace` | exec | `LeanVerus.Trace.Storage.slicePost` | [TraceWindows.lean](TraceWindows.lean) |
| `trace::IndexedTrace::snapshots` | exec | `LeanVerus.Trace.Storage.snapshots` | [Trace.lean](Trace.lean) |
| `trace::IndexedTrace::snapshots_spec` | spec | `LeanVerus.Trace.Storage.snapshots` | [Trace.lean](Trace.lean) |
| `trace::IndexedTrace::try_new` | exec | `LeanVerus.Trace.Storage.tryNewPost` | [TraceWindows.lean](TraceWindows.lean) |
| `trace::IndexedTrace::ts` | exec | `LeanVerus.Trace.Storage.times` | [Trace.lean](Trace.lean) |
| `trace::IndexedTrace::ts_spec` | spec | `LeanVerus.Trace.Storage.times` | [Trace.lean](Trace.lean) |
| `trace::IndexedTrace::wf` | spec | `LeanVerus.Trace.Storage.wfRat` | [Trace.lean](Trace.lean) |
| `trace::IndexedTrace::wf_spec` | spec | `LeanVerus.Trace.Storage.wfRat` | [Trace.lean](Trace.lean) |
| `trace::all_snapshot_values_wf` | spec | `LeanVerus.Trace.allSnapshotValuesWf` | [Trace.lean](Trace.lean) |
| `trace::lemma_rat_add_window_bounds` | proof | `LeanVerus.Trace.lemma_rat_add_window_bounds` | [TraceMembership.lean](TraceMembership.lean) |
| `trace::lemma_rat_sub_window_bounds` | proof | `LeanVerus.Trace.lemma_rat_sub_window_bounds` | [TraceMembership.lean](TraceMembership.lean) |
| `trace::monotone_times_spec` | spec | `LeanVerus.Trace.monotoneTimes` | [Trace.lean](Trace.lean) |
| `trace::strict_mono_times_spec` | spec | `LeanVerus.Trace.strictMonoTimes` | [Trace.lean](Trace.lean) |
| `trace::trace_active_domain_contains` | spec | `LeanVerus.Trace.Storage.dataDomainContains` | [TraceWindows.lean](TraceWindows.lean) |

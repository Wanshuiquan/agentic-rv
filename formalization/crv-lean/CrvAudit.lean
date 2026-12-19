import CrvBase
import CrvBlock1
import CrvBlock2
import CrvBlock3
import CrvBlock4
import CrvBlock5
import CrvBlock6
import CrvBlock7
import Lean.Util.CollectAxioms

/-!
# CRV Audit Module

Verifies that the base modules and Blocks 1 through 7 build cleanly, expose the headline
specification, compiler, and complexity theorems, and depend only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]` with zero `sorry`, custom `axiom`, or `native_decide`.
-/

section HeadlineChecks

-- Block 1: Strict bridge, horizon locality, and Dogwood correspondence
#check @CRV.indexedTrace_iff_eventSequence_of_strict
#check @CRV.CoreFormula.sat_rename
#check @CRV.CoreFormula.exR_disj
#check @CRV.CoreFormula.exR_conj_indep
#check @CRV.CoreFormula.exR_once
#check @CRV.CoreFormula.exR_eventually
#check @CRV.CoreFormula.exR_prev
#check @CRV.CoreFormula.exR_next
#check @CRV.witness_localization
#check @CRV.horizon_locality
#check @CRV.past_only_prefix_invariance
#check @CRV.watermark_stability
#check @CRV.Dogwood.dogwood_safe_fragment_sound
#check @CRV.Dogwood.open_tp_modes_diverge
#check @CRV.Dogwood.exists_tp_modes_agree

-- Block 2: Sign-split & Helly RQC (1-variable existential over R and Q) + cost
#check @CRV.signSplit_sound
#check @CRV.signSplitBoundQ_sound
#check @CRV.hellyDecideK_iff_exists
#check @CRV.hellyDecideQ_iff_exists_real
#check @CRV.hellyEvalWithCost_fst_eq
#check @CRV.hellyEvalWithCost_work_le
#check @CRV.hellyEvalWithCost_span_le
#check @CRV.hellyEvalWithCost_skips_E_when_open

-- Block 3: Sorted-cell RQC, nested symbolic elimination, relational compiler & complexity
#check @CRV.samplePointsQ_nonempty
#check @CRV.samplePointsQ_length_le
#check @CRV.samplePointsQ_strictMono
#check @CRV.mem_samplePointsQ_of_mem
#check @CRV.sorted_cell_sign_invariant
#check @CRV.sorted_cell_rqc_complete_Q_to_R
#check @CRV.QFLinearFormula.symbolicElim1_sound
#check @CRV.QFLinearFormula.vsubstCandidates_length_le
#check @CRV.QFLinearFormula.symbolicElimMany_sound
#check @CRV.nested_example_m1
#check @CRV.instantiateRel_sound
#check @CRV.rel_example_m1
#check @CRV.compileLRA_sound
#check @CRV.compileLRA_sound_indexedTrace
#check @CRV.sortedCell_cost_bound

-- Block 4: Parallel Dual Monotone Scan, Online SinceQueue/SingleAnchor & HellyDeque
#check @CrvBlock4.parallelUntil_length
#check @CrvBlock4.parallelSince_length
#check @CrvBlock4.parallelUntil_correct
#check @CrvBlock4.parallelSince_correct
#check @CrvBlock4.parallelScan_merge_work_span
#check @CrvBlock4.parallelScan_bsearch_work_span
#check @CrvBlock4.sinceQueue_inv_preserved
#check @CrvBlock4.sinceQueue_run_correct
#check @CrvBlock4.sinceQueue_amortized_bound
#check @CrvBlock4.singleAnchor_correct
#check @CrvBlock4.singleAnchor_worstCase_O1
#check @CrvBlock4.hellyDeque_inv_preserved
#check @CrvBlock4.hellyDeque_step_correct
#check @CrvBlock4.hellyDeque_step_correct_real
#check @CrvBlock4.hellyDeque_amortized_bound
#check @CrvBlock4.HellyDeque.exclCounts_work_le

-- Block 5: Efficient Discrete Integer (LIA) RQC & Symbolic/Temporal Compiler
#check @CRV.liaSignSplit_sound
#check @CRV.liaHellyDecide_iff_exists
#check @CRV.liaHelly_skips_E_when_wide
#check @CRV.buildLiaSamples_nonempty
#check @CRV.buildLiaSamples_length_le
#check @CRV.buildLiaSamples_length_le_unit
#check @CRV.buildLiaSamples_strictMono
#check @CRV.mem_buildLiaSamples_of_mem
#check @CRV.lia_rqc_complete
#check @CRV.tieredLiaDecide1_sound
#check @CRV.QFIntFormula.symbolicElimLia1_sound
#check @CRV.compileLIA_sound

-- Block 1/4/5 Incremental: DogwoodIncremental, SharedSince, LiaHellyDeque
#check @CRV.Dogwood.exactSumWindow_step_correct
#check @CRV.Dogwood.internal_clamp_unsound_example
#check @CRV.Dogwood.dedupWindow_step_correct
#check @CrvBlock4.OneSidedSharedSinceDeque.oneSidedSharedSince_step_correct
#check @CrvBlock4.OneSidedSharedSinceDeque.oneSidedSharedSince_step_correct_with_upper
#check @CrvBlock4.OneSidedSharedSinceDeque.oneSidedSharedSince_amortized_bound
#check @CrvBlock4.TwoSidedSharedSince.twoSidedSharedSince_step_correct
#check @CRV.lia_helly_euclid_min_witness
#check @CRV.lia_congr_count_pigeonhole
#check @CRV.LiaHellyDeque.liaHellyDeque_step_correct
#check @CRV.LiaHellyDeque.liaHellyDeque_pigeonhole_skips_excl

-- Block 6: Nonlinear Real Arithmetic (NRA) QE & fmt.pdf RQC
#check @CRV.sign_eval_signedPseudoRemQ_at_root
#check @CRV.nraDecide1_sound
#check @CRV.nra_sqrt2_example
#check @CRV.QFPolyFormula.symbolicElimNra1_sound
#check @CRV.QFPolyFormula.symbolicElimNraMany_sound
#check @CRV.elimPureNRA_sound
#check @CRV.fmt_rqc_sample_complete
#check @CRV.rqcCollapseCore_noExR
#check @CRV.rqcCollapseCore_sound
#check @CRV.rqcCollapseCoreWith_sound_timesInAdom
#check @CRV.compileNRA_sound
#check @CRV.compileNRA_sound_rational
#check @CRV.nra_compile_example

-- Block 3 Philly Active-Domain LRA RQC (CrvBlock3.RqcLRA)
#check @CRV.eval_extractLinearTarget_iff
#check @CRV.separateLraDBWith_sound
#check @CRV.eval_substLraVirtualPt_negInf
#check @CRV.eval_substLraVirtualPt_exact
#check @CRV.eval_substLraVirtualPt_after
#check @CRV.elimOneExR_philly_noExR
#check @CRV.elimOneExR_philly_sound
#check @CRV.rqcCollapseLraPhilly_noExR
#check @CRV.rqcCollapseLraPhilly_sound
#check @CRV.compileLraPhillyRqc_sound
#check @CRV.compileLraPhillyCTRA_sound

-- Block 5 Philly Active-Domain LIA RQC (CrvBlock5.RqcLIA)
#check @CRV.separateIntDBWith_sound
#check @CRV.eval_scaleIntFormula_iff
#check @CRV.period_multiple_invariant_IntFormula
#check @CRV.elimOneExZ_philly_noExZ
#check @CRV.elimOneExZ_philly_sound
#check @CRV.rqcCollapseLiaPhilly_noExZ
#check @CRV.rqcCollapseLiaPhilly_sound
#check @CRV.rqcCollapseLiaPhillyWith_sound_timesInAdom
#check @CRV.compileLiaPhillyRqc_noProject
#check @CRV.compileLiaPhillyRqc_sound
#check @CRV.liaEventTimesInSnapshot_window
#check @CRV.compileLiaPhillyRqcWith_noProject
#check @CRV.compileLiaPhillyRqcWith_sound

-- Block 6 Certified Interval Filtering & Cauchy Tail Closure (CrvBlock6.CertifiedIntervalFilter)
#check @CRV.evalPolyInterval_sound
#check @CRV.evalBoolNRA3_true_sound
#check @CRV.evalBoolNRA3_false_sound
#check @CRV.tail_sign_pos_sound
#check @CRV.tail_sign_neg_sound
#check @CRV.filter_definiteTrue_sound
#check @CRV.filter_definiteFalse_sound
#check @CRV.filterThenDecide_sound
#check @CRV.filterThenDecide_eq_nraDecide1
#check @CRV.filterBatchThenFallback_sound
#check @CRV.filterBatchWithGridThenFallback_sound

-- Block 7, active-domain RQC to finite relations and abstract SQL
#check @CRV.Relational.RA.sql_correct
#check @CRV.Relational.RA.query_nodup
#check @CRV.Relational.lowerReal_correct
#check @CRV.Relational.lowerInt_correct
#check @CRV.Relational.lraSQL_correct
#check @CRV.Relational.nraSQL_correct
#check @CRV.Relational.liaSQL_correct
#check @CRV.Relational.lraSQL_window
#check @CRV.Relational.nraSQL_window
#check @CRV.Relational.liaSQL_window
#check @CRV.Relational.compileReal_correct
#check @CRV.Relational.compileInt_correct
#check @CRV.Relational.past_stable
#check @CRV.Relational.watermark_stable

end HeadlineChecks

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let roots : Array Name := #[`EventSequence, `Logic, `CrvBase, `CrvBlock1, `CrvBlock2, `CrvBlock3, `CrvBlock4, `CrvBlock5, `CrvBlock6, `CrvBlock7]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if let some mod := env.getModuleIdxFor? name |>.bind (env.header.modules[·]?) then
      if roots.any (fun root => root.isPrefixOf mod.module) then
        match info with
        | .thmInfo _ | .defnInfo _ | .axiomInfo _ =>
            count := count + 1
            let axioms ← Lean.collectAxioms name
            let extra := axioms.filter (fun a => !allowed.contains a)
            unless extra.isEmpty do
              throwError "Unexpected axioms in {mod.module}: {name}: {extra}"
        | _ => pure ()
  logInfo m!"CrvAudit axiom audit passed for {count} local theorem/definition/axiom declarations."

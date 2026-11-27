import LeanQueueingTheory.Markov.PhaseMixture
import LeanQueueingTheory.ContinuousTime.RenewalEquation

/-! # Restarting a phase-type lifetime, course definition 7.2
Upon absorption, choose a fresh phase using the original initial distribution.
A restart into the same phase is still a renewal event. It is invisible when
observing just the phase state.
-/
namespace LeanQueueingTheory.Markov.PhaseType.Representation
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (R : Representation I)

noncomputable def exitRate (i : I) : ℝ := -(∑ j, R.generator i j)
noncomputable def restart (i j : I) : ℝ := R.exitRate i * R.initial j
noncomputable def renewalGenerator (i j : I) : ℝ := R.generator i j + R.restart i j

theorem exitRate_nonneg (i : I) : 0 ≤ R.exitRate i := neg_nonneg.mpr (R.row_sum i)

theorem restart_total (i : I) : ∑ j, R.restart i j = R.exitRate i := by
  have h : ∑ j, ((R.initial j : ℝ≥0) : ℝ) = 1 := by exact_mod_cast R.normalized
  simp [restart,←Finset.mul_sum,h]

theorem renewalGenerator_row (i : I) : ∑ j, R.renewalGenerator i j = 0 := by
  simp [renewalGenerator,Finset.sum_add_distrib,R.restart_total,exitRate]

theorem renewalGenerator_off_diag (i j : I) (h : i ≠ j) : 0 ≤ R.renewalGenerator i j :=
  add_nonneg (R.off_diag _ _ h) (mul_nonneg (R.exitRate_nonneg _) (R.initial j).coe_nonneg)

structure Renewal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  gaps : ℕ → Ω → ℝ
  life : Measure ℝ
  probability : IsProbabilityMeasure life
  phase_cdf : ∀ t, 0 ≤ t → cdf life t = 1 - R.survival t
  independent : iIndepFun gaps P
  law : ∀ i, HasLaw (gaps i) life P

theorem renewal_epochs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (N : R.Renewal P) (n : ℕ) :
    HasLaw (fun ω => ∑ i ∈ Finset.range (n+1), N.gaps i ω)
      (ContinuousTime.Renewal.epochLaw N.life n) P := by
  let := N.probability
  exact ContinuousTime.Renewal.epoch_hasLaw _ _ N.independent N.law n

end LeanQueueingTheory.Markov.PhaseType.Representation

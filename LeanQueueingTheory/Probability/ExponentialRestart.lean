import LeanQueueingTheory.Probability.Exponential
import LeanQueueingTheory.Probability.IidSequence
import Mathlib.MeasureTheory.Measure.Prod

/-! # Restarting an exponential interarrival sequence

On the event that the current gap exceeds the elapsed time, shift the first
gap by that time and retain all subsequent gaps. The resulting subprobability
law is the survival probability times the original product law.
-/
namespace LeanQueueingTheory.Probability.Exponential
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem shifted_restriction {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    ((expMeasure r).restrict (Ioi d)).map (fun x => x-d) =
      expMeasure r (Ioi d) • expMeasure r := by
  let := isProbabilityMeasure_expMeasure hr
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.restrict_apply ((show Measurable (fun x : ℝ => x-d) by fun_prop) measurableSet_Iic), Measure.smul_apply, smul_eq_mul]
  have he : ((fun x : ℝ => x-d) ⁻¹' Iic y) ∩ Ioi d = Ioc d (d+y) := by
    ext x
    change (x-d ≤ y ∧ d < x) ↔ (d < x ∧ x ≤ d+y)
    grind
  rw [he, ← ofReal_measureReal, ← ofReal_measureReal (μ := expMeasure r) (s := Ioi d),
    ← ofReal_measureReal (μ := expMeasure r) (s := Iic y), ← ENNReal.ofReal_mul (by positivity),
    ← cdf_eq_real, cdf_expMeasure_eq hr, survival hr hd]
  by_cases hy : 0 ≤ y
  · rw [if_pos hy, ← Iic_sdiff_Iic, measureReal_sdiff (μ := expMeasure r) (Iic_subset_Iic.mpr (le_add_of_nonneg_right hy : d ≤ d+y)) measurableSet_Iic,
      ← cdf_eq_real, ← cdf_eq_real, cdf_expMeasure_eq hr, cdf_expMeasure_eq hr,
      if_pos (add_nonneg hd hy), if_pos hd, mul_add, neg_add, Real.exp_add]
    congr 1
    ring
  · simp [if_neg hy, Ioc_eq_empty (by linarith : ¬ d < d+y)]

abbrev Gaps := ℕ → ℝ

noncomputable def gapLaw (r : ℝ) : Measure Gaps := Measure.infinitePi (fun _ : ℕ => expMeasure r)

open IidSequence

/-- The new sequence after waiting `d` units with no arrival. -/
def excess (d : ℝ) (w : Gaps) : Gaps := prepend (w 0-d) (suffix 1 w)

@[fun_prop] theorem measurable_excess : Measurable (fun p : ℝ × Gaps => excess p.1 p.2) := by
  exact measurable_prepend.comp ((((measurable_pi_apply 0).comp measurable_snd).sub measurable_fst).prodMk
    ((measurable_suffix (α := ℝ) 1).comp measurable_snd))

set_option maxHeartbeats 600000 in
theorem excess_slice {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) {B : Set Gaps} (hB : MeasurableSet B) :
    gapLaw r {w | d < w 0 ∧ excess d w ∈ B} = expMeasure r (Ioi d) * gapLaw r B := by
  let := isProbabilityMeasure_expMeasure hr
  let : IsProbabilityMeasure (gapLaw r) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let A : Set (ℝ × Gaps) := {z | d < z.1 ∧ prepend (z.1-d) z.2 ∈ B}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurable_prepend.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd)) hB)
  have hprod := prepend_law (expMeasure r)
  have hsplit := head_tail_law (expMeasure r)
  have hsec (v : Gaps) : expMeasure r ((fun x => (x,v)) ⁻¹' A) =
      expMeasure r (Ioi d) * expMeasure r {x | prepend x v ∈ B} := by
    let C : Set ℝ := {x | prepend x v ∈ B}
    have hC : MeasurableSet C := (measurable_prepend.comp (measurable_id.prodMk measurable_const)) hB
    have he := congrArg (fun m : Measure ℝ => m C) (shifted_restriction hr hd)
    simp only [Measure.map_apply (show Measurable (fun x : ℝ => x-d) by fun_prop) hC,
      Measure.restrict_apply ((show Measurable (fun x : ℝ => x-d) by fun_prop) hC),
      Measure.smul_apply, smul_eq_mul] at he
    rw [← he]
    congr 1
    ext x
    change (_ ∧ _) ↔ (_ ∧ _)
    exact and_comm
  calc
    _ = ((expMeasure r).prod (gapLaw r)) A := hsplit.measure_eq hA
    _ = _ := by
      rw [Measure.prod_apply_symm hA]
      simp_rw [hsec]
      have hmeas := measurable_prepend hB
      have hfun : Measurable (fun v : Gaps => expMeasure r {x | prepend x v ∈ B}) :=
        measurable_measure_prodMk_right (μ := expMeasure r) hmeas
      rw [lintegral_const_mul _ hfun]
      congr 1
      have he := congrArg (fun m : Measure Gaps => m B) hprod.map_eq
      change ((expMeasure r).prod (gapLaw r)).map (fun z => prepend z.1 z.2) B = gapLaw r B at he
      rw [Measure.map_apply measurable_prepend hB, Measure.prod_apply_symm hmeas] at he
      exact he

end LeanQueueingTheory.Probability.Exponential

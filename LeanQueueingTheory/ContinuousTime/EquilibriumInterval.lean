import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Age and residual lifetime under equilibrium interval sampling

Use the occupation measure of positions inside a renewal interval. Integrating
Lebesgue position against the interarrival law automatically biases interval
length by its duration. Normalization requires a finite positive mean.
-/
namespace LeanQueueingTheory.ContinuousTime.EquilibriumInterval
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Coordinates are position in the interval and total length. -/
def region : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 < z.2}

private theorem region_measurable : MeasurableSet region :=
  (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_snd)

noncomputable def occupation : Measure (ℝ × ℝ) := (volume.prod μ).restrict region

theorem total_occupation : occupation μ univ = ∫⁻ x, ENNReal.ofReal x ∂μ := by
  rw [occupation, Measure.restrict_apply_univ, Measure.prod_apply_symm region_measurable]
  apply lintegral_congr
  intro x
  change volume (Ico 0 x) = _
  simp

noncomputable def joint : Measure (ℝ × ℝ) := cond (volume.prod μ) region

theorem mass_eq_mean (hn : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable (fun x : ℝ => x) μ) :
    occupation μ univ = ENNReal.ofReal (∫ x, x ∂μ) := by
  rw [total_occupation, ofReal_integral_eq_lintegral_ofReal hi hn]

theorem joint_isProbability (hn : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) : IsProbabilityMeasure (joint μ) := by
  have he := mass_eq_mean μ hn hi
  rw [occupation, Measure.restrict_apply_univ] at he
  apply cond_isProbabilityMeasure_of_finite
  · rw [he]
    exact (ENNReal.ofReal_pos.mpr hm).ne'
  · rw [he]
    exact ENNReal.ofReal_ne_top

/-- The CDF numerator for age is the integrated interarrival tail. -/
theorem age_occupation (t : ℝ) :
    occupation μ (Prod.fst ⁻¹' Iic t) = ∫⁻ u in Icc 0 t, μ (Ioi u) := by
  rw [occupation, Measure.restrict_apply (measurable_fst measurableSet_Iic),
    Measure.prod_apply ((measurable_fst measurableSet_Iic).inter region_measurable),
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ Icc 0 t
  · rw [indicator_of_mem hu]
    congr 1
    ext x
    simp [region, hu.1, hu.2]
  · rw [indicator_of_notMem hu]
    have he : Prod.mk u ⁻¹' (Prod.fst ⁻¹' Iic t ∩ region) = ∅ := by
      ext x
      simp [region]
      grind
    rw [he, measure_empty]

/-- Reflection inside each interval preserves the distribution of position. -/
theorem residual_occupation (t : ℝ) :
    occupation μ ((fun z : ℝ × ℝ => z.2 - z.1) ⁻¹' Iic t) =
      occupation μ (Prod.fst ⁻¹' Iic t) := by
  have hr : MeasurableSet ((fun z : ℝ × ℝ => z.2 - z.1) ⁻¹' Iic t) := (measurable_snd.sub measurable_fst) (measurableSet_Iic (a := t))
  have ha : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Iic t) := measurable_fst (measurableSet_Iic (a := t))
  rw [occupation, Measure.restrict_apply hr, Measure.restrict_apply ha,
    Measure.prod_apply_symm (hr.inter region_measurable),
    Measure.prod_apply_symm (ha.inter region_measurable)]
  apply lintegral_congr
  intro x
  have hres : (fun u : ℝ => (u,x)) ⁻¹' ((fun z : ℝ × ℝ => z.2 - z.1) ⁻¹' Iic t ∩ region)
      = Ico (max 0 (x-t)) x := by
    ext u
    change (x - u ≤ t ∧ 0 ≤ u ∧ u < x) ↔ max 0 (x-t) ≤ u ∧ u < x
    rw [max_le_iff]
    grind
  rw [hres, Real.volume_Ico]
  by_cases h : x ≤ t
  · have ha' : (fun u : ℝ => (u,x)) ⁻¹' (Prod.fst ⁻¹' Iic t ∩ region) = Ico 0 x := by
      ext u
      simp [region]
      grind
    rw [ha', Real.volume_Ico, max_eq_left (sub_nonpos.mpr h)]
  · have ha' : (fun u : ℝ => (u,x)) ⁻¹' (Prod.fst ⁻¹' Iic t ∩ region) = Icc 0 t := by
      ext u
      simp [region]
      grind
    rw [ha', Real.volume_Icc, max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
    congr 1
    ring

/-- Equilibrium version of theorem 2.4, both CDFs under the normalized joint law. -/
theorem equilibrium_cdfs (hn : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) (t : ℝ) :
    let H := (∫⁻ u in Icc 0 t, μ (Ioi u)).toReal / (∫ x, x ∂μ)
    cdf ((joint μ).map Prod.fst) t = H ∧
      cdf ((joint μ).map (fun z => z.2 - z.1)) t = H := by
  let := joint_isProbability μ hn hi hm
  have h (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
      cdf ((joint μ).map f) t =
        (occupation μ (f ⁻¹' Iic t)).toReal / (∫ x, x ∂μ) := by
    let := Measure.isProbabilityMeasure_map (μ := joint μ) hf.aemeasurable
    rw [cdf_eq_real, map_measureReal_apply hf measurableSet_Iic, measureReal_def]
    have he := mass_eq_mean μ hn hi
    rw [occupation, Measure.restrict_apply_univ] at he
    change (((volume.prod μ) region)⁻¹ * occupation μ (f ⁻¹' Iic t)).toReal = _
    rw [he, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hm.le]
    ring
  dsimp only
  rw [h _ measurable_fst, h (fun z => z.2 - z.1) (by fun_prop), residual_occupation,
    age_occupation]
  exact ⟨rfl,rfl⟩

end LeanQueueingTheory.ContinuousTime.EquilibriumInterval

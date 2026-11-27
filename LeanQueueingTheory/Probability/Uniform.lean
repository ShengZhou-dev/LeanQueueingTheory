import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.CDF
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Continuous uniform lifetimes (course definition 2.2)

The interval must have positive length. The zero-length deterministic law is
provided separately, since conditioning Lebesgue measure on a singleton is zero.
-/
namespace LeanQueueingTheory.Probability.Uniform
open MeasureTheory ProbabilityTheory Set

structure Parameters where
  left : ℝ
  right : ℝ
  lt : left < right

noncomputable def law (p : Parameters) : Measure ℝ := cond volume (Icc p.left p.right)

theorem interval_ne_zero (p : Parameters) : volume (Icc p.left p.right) ≠ 0 := by
  simpa [Real.volume_Icc] using p.lt

instance (p : Parameters) : IsProbabilityMeasure (law p) :=
  cond_isProbabilityMeasure_of_finite (interval_ne_zero p) (by simp)

theorem integrable_continuous (p : Parameters) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (law p) :=
  hf.integrableOn_Icc.smul_measure (by simpa using interval_ne_zero p)

theorem integral_eq (p : Parameters) (f : ℝ → ℝ) :
    ∫ x, f x ∂law p = (p.right - p.left)⁻¹ * ∫ x in p.left..p.right, f x := by
  rw [law, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.lt.le), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le p.lt.le]

theorem cdf_eq (p : Parameters) (t : ℝ) :
    cdf (law p) t = if t < p.left then 0 else
      if p.right ≤ t then 1 else (t - p.left) / (p.right - p.left) := by
  rw [cdf_eq_real, law, measureReal_def, cond_apply measurableSet_Icc]
  have hi : Icc p.left p.right ∩ Iic t = Icc p.left (min p.right t) := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]
    tauto
  rw [hi, ENNReal.toReal_mul, ENNReal.toReal_inv, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.lt.le)]
  split_ifs with hl hr
  · rw [min_eq_right (lt_trans hl p.lt).le, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hl.le)]
    simp
  · rw [min_eq_left hr, ENNReal.toReal_ofReal (sub_nonneg.mpr p.lt.le)]
    exact inv_mul_cancel₀ (sub_pos.mpr p.lt).ne'
  · rw [min_eq_right (le_of_not_ge hr), ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_not_gt hl))]
    ring

theorem mean (p : Parameters) : ∫ x : ℝ, x ∂law p = (p.left + p.right) / 2 := by
  rw [integral_eq, integral_id]
  have h : p.right - p.left ≠ 0 := (sub_pos.mpr p.lt).ne'
  field_simp
  ring

theorem secondMoment (p : Parameters) :
    ∫ x : ℝ, x ^ 2 ∂law p = (p.left ^ 2 + p.left * p.right + p.right ^ 2) / 3 := by
  rw [integral_eq, integral_pow]
  have h : p.right - p.left ≠ 0 := (sub_pos.mpr p.lt).ne'
  norm_num
  field_simp
  ring

theorem variance_eq (p : Parameters) :
    variance (fun x : ℝ => x) (law p) = (p.right - p.left)^2 / 12 := by
  have hm : MemLp (fun x : ℝ => x) 2 (law p) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_continuous p (continuous_id.pow 2))
  rw [variance_eq_sub hm]
  change (∫ x : ℝ, x ^ 2 ∂law p) - (∫ x : ℝ, x ∂law p)^2 = _
  rw [secondMoment, mean]
  ring

end LeanQueueingTheory.Probability.Uniform

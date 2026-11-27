import LeanQueueingTheory.Probability.ExponentialMoments

/-! # Rayleigh lifetimes via an exponential square (course definition 2.7)

Construct a probability measure and prove its CDF and two moments.
The polar-coordinate proof for two independent Gaussian coordinates is in
`Probability.GaussianRadius`.
-/
namespace LeanQueueingTheory.Probability.Rayleigh
open MeasureTheory ProbabilityTheory Set Real

noncomputable def law (scale : ℝ) : Measure ℝ :=
  (expMeasure 1).map (fun x => scale * sqrt (2 * x))

private instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

instance (scale : ℝ) : IsProbabilityMeasure (law scale) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

private theorem exponential_nonneg : ∀ᵐ x : ℝ ∂expMeasure 1, 0 ≤ x := by
  have h : (expMeasure 1).real (Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one]
    norm_num
  have hz : expMeasure 1 (Iic 0) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
  have he : ∀ᵐ x : ℝ ∂expMeasure 1, x ∈ Ioi 0 := by
    rw [ae_iff]
    change expMeasure 1 ((Ioi (0 : ℝ))ᶜ) = 0
    rw [compl_Ioi]
    exact hz
  exact he.mono (fun _ hx => hx.le)

theorem cdf_eq {scale : ℝ} (hs : 0 < scale) (t : ℝ) :
    cdf (law scale) t = if 0 ≤ t then 1 - exp (-t ^ 2 / (2 * scale ^ 2)) else 0 := by
  rw [cdf_eq_real, law, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  by_cases ht : 0 ≤ t
  · have he : (fun x : ℝ => scale * sqrt (2 * x)) ⁻¹' Iic t =
        Iic (t ^ 2 / (2 * scale ^ 2)) := by
      ext x
      simp only [mem_preimage, mem_Iic]
      rw [← le_div_iff₀' hs, sqrt_le_left (div_nonneg ht hs.le)]
      have hd : scale ^ 2 ≠ 0 := pow_ne_zero _ hs.ne'
      constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith
    rw [he, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, if_pos ht,
      if_pos (by positivity)]
    congr 2
    ring
  · have he : (fun x : ℝ => scale * sqrt (2 * x)) ⁻¹' Iic t = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      exact not_le.mpr ((lt_of_not_ge ht).trans_le (mul_nonneg hs.le (sqrt_nonneg _)))
    rw [he, measureReal_empty, if_neg ht]

theorem integrable_identity (scale : ℝ) : Integrable (fun x : ℝ => x) (law scale) := by
  rw [law, integrable_map_measure (by fun_prop) (by fun_prop)]
  have h := Exponential.integrable_rpow zero_lt_one (by norm_num : (-1 : ℝ) < 1 / 2)
  have he : (fun x : ℝ => scale * sqrt (2 * x)) =
      (fun x => (scale * sqrt 2) * x ^ (1 / 2 : ℝ)) := by
    ext x
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp_rw [sqrt_eq_rpow]
    ring
  change Integrable (fun x : ℝ => scale * sqrt (2 * x)) (expMeasure 1)
  rw [he]
  exact h.const_mul _

theorem mean (scale : ℝ) : ∫ x : ℝ, x ∂law scale = scale * sqrt (Real.pi / 2) := by
  rw [law, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_eq_rpow]
  simp_rw [← mul_assoc]
  rw [integral_const_mul, Exponential.moment_rpow zero_lt_one (by norm_num)]
  have hg : Gamma ((1 : ℝ) / 2 + 1) = sqrt Real.pi / 2 := by
    rw [Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  rw [hg]
  norm_num only [one_div, inv_one, one_rpow, one_mul]
  simp_rw [← sqrt_eq_rpow]
  rw [sqrt_div pi_nonneg]
  have h2 : sqrt (2 : ℝ) ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem integrable_sq (scale : ℝ) : Integrable (fun x : ℝ => x ^ 2) (law scale) := by
  rw [law, integrable_map_measure (by fun_prop) (by fun_prop)]
  have h := (Exponential.integrable_power zero_lt_one 1).const_mul (2 * scale ^ 2)
  apply h.congr
  filter_upwards [exponential_nonneg] with x hx
  simp only [Function.comp_def, pow_one, mul_pow]
  rw [sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hx)]
  ring

theorem secondMoment (scale : ℝ) : ∫ x : ℝ, x ^ 2 ∂law scale = 2 * scale ^ 2 := by
  rw [law, integral_map (by fun_prop) (by fun_prop)]
  calc
    _ = ∫ x : ℝ, (2 * scale ^ 2) * x ∂expMeasure 1 := by
      apply integral_congr_ae
      filter_upwards [exponential_nonneg] with x hx
      rw [mul_pow, sq_sqrt (mul_nonneg (by norm_num) hx)]
      ring
    _ = _ := by rw [integral_const_mul, Exponential.mean zero_lt_one]; ring

theorem variance_eq (scale : ℝ) :
    variance (fun x : ℝ => x) (law scale) = (2 - Real.pi / 2) * scale ^ 2 := by
  have hm : MemLp (fun x : ℝ => x) 2 (law scale) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (integrable_sq scale)
  rw [variance_eq_sub hm]
  change (∫ x : ℝ, x ^ 2 ∂law scale) - (∫ x : ℝ, x ∂law scale)^2 = _
  rw [secondMoment, mean, mul_pow, sq_sqrt (by positivity)]
  ring

end LeanQueueingTheory.Probability.Rayleigh

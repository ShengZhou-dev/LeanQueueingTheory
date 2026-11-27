import LeanQueueingTheory.Probability.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Moments.Variance

/-! # All natural moments of exponential lifetimes

Course definition 2.3: the rate, not the mean, is the parameter. Integrability is
proved before interpreting the Bochner integrals as moments.
-/
namespace LeanQueueingTheory.Probability.Exponential
open MeasureTheory ProbabilityTheory Set Real

private theorem density_mul {rate : ℝ} (hr : 0 < rate) (f : ℝ → ℝ) (x : ℝ) :
    f x * (exponentialPDF rate x).toReal =
      (Ici 0).indicator (fun y => rate * (f y * exp (-(rate * y)))) x := by
  by_cases hx : 0 ≤ x
  · rw [exponentialPDF_of_nonneg hx, ENNReal.toReal_ofReal (by positivity),
      indicator_of_mem (show x ∈ Ici 0 from hx)]
    ring
  · rw [exponentialPDF_of_neg (lt_of_not_ge hx), ENNReal.toReal_zero, mul_zero,
      indicator_of_notMem (show x ∉ Ici 0 from hx)]

theorem integral_eq {rate : ℝ} (hr : 0 < rate) (f : ℝ → ℝ) :
    ∫ x, f x ∂expMeasure rate = rate * ∫ x in Ioi 0, f x * exp (-(rate * x)) := by
  change ∫ x, f x ∂volume.withDensity (exponentialPDF rate) = _
  have hm : Measurable (exponentialPDF rate) := (measurable_exponentialPDFReal rate).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (by simp [exponentialPDF])]
  simp only [smul_eq_mul, mul_comm ((exponentialPDF rate _).toReal)]
  simp_rw [density_mul hr]
  rw [integral_indicator measurableSet_Ici, integral_const_mul, integral_Ici_eq_integral_Ioi]

/-- Fractional moments needed for transformations such as Rayleigh lifetimes. -/
theorem integrable_rpow {rate q : ℝ} (hr : 0 < rate) (hq : -1 < q) :
    Integrable (fun x : ℝ => x ^ q) (expMeasure rate) := by
  change Integrable _ (volume.withDensity (exponentialPDF rate))
  have hm : Measurable (exponentialPDF rate) := (measurable_exponentialPDFReal rate).ennreal_ofReal
  rw [integrable_withDensity_iff hm (by simp [exponentialPDF])]
  simp_rw [density_mul hr (fun x : ℝ => x ^ q)]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Ici
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  change Integrable _ (volume.restrict (Ioi (0 : ℝ)))
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow hq zero_lt_one hr
  simpa only [rpow_one, neg_mul] using h.const_mul rate

theorem moment_rpow {rate q : ℝ} (hr : 0 < rate) (hq : -1 < q) :
    ∫ x : ℝ, x ^ q ∂expMeasure rate = rate * ((1 / rate) ^ (q + 1) * Gamma (q + 1)) := by
  rw [integral_eq hr]
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := q + 1) (by linarith) hr
  simpa only [add_sub_cancel_right] using congrArg (rate * ·) h

theorem integrable_power {rate : ℝ} (hr : 0 < rate) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (expMeasure rate) := by
  change Integrable _ (volume.withDensity (exponentialPDF rate))
  have hm : Measurable (exponentialPDF rate) := (measurable_exponentialPDFReal rate).ennreal_ofReal
  rw [integrable_withDensity_iff hm (by simp [exponentialPDF])]
  simp_rw [density_mul hr (fun x : ℝ => x ^ n)]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Ici
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  change Integrable _ (volume.restrict (Ioi (0 : ℝ)))
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1)
    (by have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith) zero_lt_one hr
  simpa only [rpow_natCast, rpow_one, neg_mul] using h.const_mul rate

theorem moment {rate : ℝ} (hr : 0 < rate) (n : ℕ) :
    ∫ x : ℝ, x ^ n ∂expMeasure rate = (n.factorial : ℝ) / rate ^ n := by
  rw [integral_eq hr]
  have hi := integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hr
  simp only [add_sub_cancel_right, rpow_natCast, rpow_add (by positivity : 0 < (1 / rate)),
    rpow_one, Gamma_nat_eq_factorial] at hi
  rw [hi]
  simp only [div_pow, one_pow]
  have hn : rate ≠ 0 := hr.ne'
  field_simp

theorem mean {rate : ℝ} (hr : 0 < rate) : ∫ x : ℝ, x ∂expMeasure rate = 1 / rate := by
  simpa using moment hr 1

theorem secondMoment {rate : ℝ} (hr : 0 < rate) :
    ∫ x : ℝ, x ^ 2 ∂expMeasure rate = 2 / rate ^ 2 := by
  simpa using moment hr 2

theorem variance_eq {rate : ℝ} (hr : 0 < rate) :
    variance (fun x : ℝ => x) (expMeasure rate) = 1 / rate ^ 2 := by
  let := isProbabilityMeasure_expMeasure hr
  have hm : MemLp (fun x : ℝ => x) 2 (expMeasure rate) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (integrable_power hr 2)
  rw [variance_eq_sub hm]
  change (∫ x : ℝ, x ^ 2 ∂expMeasure rate) - (∫ x : ℝ, x ∂expMeasure rate)^2 = _
  rw [secondMoment hr, mean hr]
  have hn : rate ≠ 0 := hr.ne'
  field_simp
  ring

end LeanQueueingTheory.Probability.Exponential

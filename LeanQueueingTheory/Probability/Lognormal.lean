import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Lognormal lifetimes (course definition 2.8)

Construct the distribution as the exponential pushforward of a Gaussian. This
file proves support, the inverse log transform and all natural moments, including
variance and the explicit transformed density for positive variance.
-/
namespace LeanQueueingTheory.Probability.Lognormal
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

noncomputable def law (location : ℝ) (varianceParameter : ℝ≥0) : Measure ℝ :=
  (gaussianReal location varianceParameter).map exp

instance (location : ℝ) (v : ℝ≥0) : IsProbabilityMeasure (law location v) :=
  Measure.isProbabilityMeasure_map measurable_exp.aemeasurable

theorem positive (location : ℝ) (v : ℝ≥0) : (law location v) (Ioi 0) = 1 := by
  rw [law, Measure.map_apply measurable_exp measurableSet_Ioi]
  have h : exp ⁻¹' Ioi 0 = univ := by ext x; simp [exp_pos]
  rw [h, measure_univ]

theorem log_map (location : ℝ) (v : ℝ≥0) :
    (law location v).map log = gaussianReal location v := by
  rw [law, Measure.map_map measurable_log measurable_exp]
  simp [Function.comp_def]

/-- The logarithmic Jacobian gives the Lebesgue density on the positive
half-line. Mathlib's Gaussian parameter v is the variance. -/
theorem density {location : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    law location v = volume.withDensity ((Ioi 0).indicator
      (fun x : ℝ => ENNReal.ofReal |x⁻¹| * gaussianPDF location v (log x))) := by
  ext s hs
  rw [law, Measure.map_apply measurable_exp hs, gaussianReal_of_var_ne_zero _ hv,
    withDensity_apply _ (measurable_exp hs), withDensity_apply _ hs,
    lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have he : exp ⁻¹' s = log '' (Ioi 0 ∩ s) := by
    ext y
    constructor
    · intro hy
      exact ⟨exp y, ⟨exp_pos y,hy⟩,log_exp y⟩
    · rintro ⟨x,⟨hx,hxs⟩,rfl⟩
      simpa [exp_log hx] using hxs
  rw [he]
  exact lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi.inter hs)
    (fun x hx => (hasDerivAt_log hx.1.ne').hasDerivWithinAt)
    (log_injOn_pos.mono inter_subset_left) _

theorem zero_variance (location : ℝ) : law location 0 = Measure.dirac (exp location) := by
  simp [law, Measure.map_dirac' measurable_exp]

theorem integrable_power (location : ℝ) (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (law location v) := by
  rw [law, integrable_map_measure (by fun_prop) measurable_exp.aemeasurable]
  simpa [Function.comp_def, ← exp_nat_mul] using
    (integrable_exp_mul_gaussianReal (μ := location) (v := v) (n : ℝ))

theorem moment (location : ℝ) (v : ℝ≥0) (n : ℕ) :
    ∫ x : ℝ, x ^ n ∂law location v = exp (location * n + v * (n : ℝ)^2 / 2) := by
  rw [law, integral_map measurable_exp.aemeasurable (by fun_prop)]
  simp only [← exp_nat_mul]
  change mgf (fun x : ℝ => x) (gaussianReal location v) n = _
  rw [mgf_fun_id_gaussianReal]

theorem mean (location : ℝ) (v : ℝ≥0) :
    ∫ x : ℝ, x ∂law location v = exp (location + v / 2) := by
  simpa using moment location v 1

theorem secondMoment (location : ℝ) (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂law location v = exp (2 * location + 2 * v) := by
  convert! moment location v 2 using 1
  congr 1
  norm_num
  ring

theorem variance_eq (location : ℝ) (v : ℝ≥0) :
    variance (fun x : ℝ => x) (law location v) =
      (exp v - 1) * exp (2 * location + v) := by
  have hm : MemLp (fun x : ℝ => x) 2 (law location v) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_power location v 2)
  rw [variance_eq_sub hm]
  change (∫ x : ℝ, x ^ 2 ∂law location v) - (∫ x : ℝ, x ∂law location v)^2 = _
  rw [secondMoment, mean, ← exp_nat_mul]
  have h : (2 : ℝ) * (location + v / 2) = 2 * location + v := by ring
  norm_num only [Nat.cast_ofNat] at *
  rw [h]
  rw [show 2 * location + 2 * (v : ℝ) = (v : ℝ) + (2 * location + v) by ring, exp_add]
  ring

end LeanQueueingTheory.Probability.Lognormal

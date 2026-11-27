import LeanQueueingTheory.Probability.Rayleigh
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Prod

/-! # Radius of two independent centered Gaussians (Definition 2.7) -/
namespace LeanQueueingTheory.Probability.Rayleigh
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

noncomputable def radius (p : ℝ × ℝ) := sqrt (p.1 ^ 2 + p.2 ^ 2)

private theorem radius_polar (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    radius (polarCoord.symm p) = p.1 := by
  have tr := sin_sq_add_cos_sq p.2
  rw [radius, polarCoord_symm_apply]
  dsimp only
  rw [mul_pow, mul_pow, ← mul_add, add_comm (cos _ ^ 2), tr, mul_one, sqrt_sq hp]

private theorem joint_pdf (v : ℝ≥0) (x y : ℝ) :
    gaussianPDFReal 0 v x * gaussianPDFReal 0 v y =
      (2 * π * v)⁻¹ * exp (-(x ^ 2 + y ^ 2) / (2 * v)) := by
  unfold gaussianPDFReal
  simp only [sub_zero]
  rw [show ∀ a b c : ℝ, (a * b) * (a * c) = (a ^ 2) * (b * c) by intros; ring, ← exp_add, inv_pow,
    sq_sqrt (by positivity)]
  congr 2
  ring

private theorem radial_integral {v t : ℝ} (hv : 0 < v) :
    (∫ u in (0 : ℝ)..t, u * exp (-u ^ 2 / (2 * v))) = v * (1 - exp (-t ^ 2 / (2 * v))) := by
  have der (x : ℝ) : HasDerivAt (fun y : ℝ => -v * exp (-y ^ 2 / (2 * v))) (x * exp (-x ^ 2 / (2 * v))) x := by
    convert! (((((hasDerivAt_pow 2 x).neg).div_const (2 * v)).exp).const_mul (-v)) using 1
    simp only [Pi.neg_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun x _ => der x)
    ((show Continuous (fun u : ℝ => u * exp (-u ^ 2 / (2 * v))) by fun_prop).intervalIntegrable ..)
  rw [h]; simp; ring

/-- The CDF of the radius, computed from the joint Gaussian density in
polar coordinates. The angle integral is 2π and the radial Jacobian is u. -/
theorem gaussian_disk (v : ℝ≥0) (hv : 0 < v) {t : ℝ} (ht : 0 ≤ t) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).real (radius ⁻¹' Iic t) =
      1 - exp (-t ^ 2 / (2 * v)) := by
  let D := radius ⁻¹' Iic t
  have hD : MeasurableSet D := (show Measurable radius by unfold radius; fun_prop) measurableSet_Iic
  let f := fun p : ℝ × ℝ => gaussianPDFReal 0 v p.1 * gaussianPDFReal 0 v p.2
  have hmass : ((gaussianReal 0 v).prod (gaussianReal 0 v)).real D = ∫ p in D, f p := by
    rw [measureReal_def, gaussianReal_of_var_ne_zero _ hv.ne', prod_withDensity
      (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), withDensity_apply _ hD]
    rw [← integral_toReal (by fun_prop) (ae_of_all _ fun _ =>
      ENNReal.mul_lt_top (by simp [gaussianPDF]) (by simp [gaussianPDF]))]
    simp only [ENNReal.toReal_mul, toReal_gaussianPDF]
    rfl
  rw [hmass, ← integral_indicator hD, ← integral_comp_polarCoord_symm]
  let K : ℝ := (2 * π * v)⁻¹
  let g := fun u : ℝ => u * exp (-u ^ 2 / (2 * v))
  have step (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
      p.1 • D.indicator f (polarCoord.symm p) =
      ((Iic t).indicator g p.1) * K := by
    have hp' : 0 < p.1 := hp.1
    have hin : polarCoord.symm p ∈ D ↔ p.1 ≤ t := by
      change radius (polarCoord.symm p) ≤ t ↔ _; rw [radius_polar p hp'.le]
    by_cases ht' : p.1 ≤ t
    · rw [indicator_of_mem (hin.mpr ht'), indicator_of_mem (show p.1 ∈ Iic t from ht')]
      dsimp only [f, g, K, smul_eq_mul]
      rw [joint_pdf]
      have e := congrArg (fun x : ℝ => x ^ 2) (radius_polar p hp'.le)
      change (sqrt (_ ^ 2 + _ ^ 2)) ^ 2 = _ at e
      rw [sq_sqrt (by positivity)] at e
      rw [e]; ring
    · rw [indicator_of_notMem (fun h => ht' (hin.mp h)), indicator_of_notMem (show p.1 ∉ Iic t from ht'), smul_zero, zero_mul]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet step, polarCoord_target, Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul ((Iic t).indicator g) (fun _ => K), setIntegral_indicator measurableSet_Iic]
  rw [show Ioi (0 : ℝ) ∩ Iic t = Ioc 0 t by rfl, ← intervalIntegral.integral_of_le ht, radial_integral (by exact_mod_cast hv),
    setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [pi_pos])]
  dsimp only [K, smul_eq_mul]
  have hv' : (0 : ℝ) < v := hv
  field_simp [hv'.ne', pi_pos.ne']; ring

/-- The course Rayleigh law for a pair on an arbitrary probability space.
For zero variance both coordinates and the radius vanish almost surely. -/
theorem gaussian_radius {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (v : ℝ≥0) (hx : HasLaw X (gaussianReal 0 v) P) (hy : HasLaw Y (gaussianReal 0 v) P)
    (ind : IndepFun X Y P) : HasLaw (fun ω => sqrt ((X ω) ^ 2 + (Y ω) ^ 2)) (law (sqrt v)) P := by
  have hm : Measurable radius := by unfold radius; fun_prop
  apply HasLaw.fun_comp (Y := radius) _ (ind.hasLaw_prod hx hy)
  refine ⟨hm.aemeasurable, ?_⟩
  by_cases hv : v = 0
  · subst v
    simp only [gaussianReal_zero_var, Measure.dirac_prod_dirac, Measure.map_dirac' hm]
    simp [radius, law]
  · have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    let := Measure.isProbabilityMeasure_map (μ := (gaussianReal 0 v).prod (gaussianReal 0 v)) hm.aemeasurable
    apply (Measure.cdf_eq_iff _ _).mp
    ext t
    rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic,
      cdf_eq (sqrt_pos.mpr hv'), sq_sqrt v.coe_nonneg]
    split_ifs with ht
    · exact gaussian_disk v (pos_iff_ne_zero.mpr hv) ht
    · have he : radius ⁻¹' Iic t = ∅ := by
        ext p; change (radius p ≤ t) ↔ False
        exact iff_false_intro (not_le.mpr ((lt_of_not_ge ht).trans_le (sqrt_nonneg _)))
      rw [he, measureReal_empty]

/-- The textbook value of the squared coefficient of variation, rounded to
two decimal places, follows from these rational bounds. -/
theorem scv {s : ℝ} (hs : 0 < s) :
    let c := variance (fun x : ℝ => x) (law s) / (∫ x : ℝ, x ∂law s) ^ 2
    c = 4 / π - 1 ∧ 0.273 < c ∧ c < 0.274 := by
  dsimp only
  rw [variance_eq, mean, mul_pow, sq_sqrt (by positivity)]
  have eq : (2 - π / 2) * s ^ 2 / (s ^ 2 * (π / 2)) = 4 / π - 1 := by field_simp [hs.ne', pi_pos.ne']; ring
  rw [eq]
  constructor
  · rfl
  constructor
  · have bound : 1.273 * π < 4 := by linarith [pi_lt_d4]
    linarith [(lt_div_iff₀ pi_pos).mpr bound]
  · have bound : 4 < 1.274 * π := by linarith [pi_gt_d4]
    linarith [(div_lt_iff₀ pi_pos).mpr bound]

end LeanQueueingTheory.Probability.Rayleigh

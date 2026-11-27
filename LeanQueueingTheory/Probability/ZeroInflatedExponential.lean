import Mathlib.Probability.HasLaw
import LeanQueueingTheory.Probability.ExponentialMoments
import Mathlib.Probability.Distributions.Bernoulli

/-! # An exponential delay with an atom at zero -/
namespace LeanQueueingTheory.Probability.ZeroInflatedExponential
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable def law (b : unitInterval) (r : ℝ) : Measure ℝ :=
  unitInterval.toNNReal b • expMeasure r + unitInterval.toNNReal (unitInterval.symm b) • Measure.dirac 0

theorem probability (b : unitInterval) {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (law b r) := by
  let := isProbabilityMeasure_expMeasure hr
  constructor
  simp only [law,Measure.add_apply,Measure.smul_apply,measure_univ,ENNReal.smul_def, smul_eq_mul, mul_one,
    ← ENNReal.coe_add,ENNReal.coe_eq_one]
  apply Subtype.ext
  simp

theorem rightTail (b : unitInterval) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (law b r).real (Ioi t) = (b:ℝ)*Real.exp (-(r*t)) := by
  let := isProbabilityMeasure_expMeasure hr
  rw [measureReal_def,law,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,show Measure.dirac (0:ℝ) (Ioi t) = 0 by simp [ht]]
  simp only [smul_zero,add_zero,ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_toReal,unitInterval.coe_toNNReal]
  exact congrArg ((b:ℝ)* ·) (Exponential.survival hr ht)

theorem cdf_nonneg (b : unitInterval) {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    cdf (law b r) x = 1 - (b:ℝ)*Real.exp (-(r*x)) := by
  let := probability b hr
  rw [cdf_eq_real,← compl_Ioi,probReal_compl_eq_one_sub measurableSet_Ioi,rightTail b hr hx]

theorem laplace (b : unitInterval) {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) :
    ∫ x, Real.exp (-(θ*x)) ∂law b r = 1-(b:ℝ)+(b:ℝ)*r/(r+θ) := by
  let := isProbabilityMeasure_expMeasure hr
  have hpos : 0 < r+θ := add_pos_of_pos_of_nonneg hr hθ
  have pair (x : ℝ) : Real.exp (-(θ*x)) * Real.exp (-(r*x)) = Real.exp ((-(r+θ))*x) := by
    rw [← Real.exp_add]; congr 1; ring
  have ht : Integrable (fun x => Real.exp (-(θ*x))) (expMeasure r) := by
    have he : expMeasure r (Iic 0) = 0 := by
      rw [← ofReal_measureReal,← cdf_eq_real,cdf_expMeasure_eq hr]; simp
    have hae : ∀ᵐ x ∂expMeasure r, 0 < x := by
      rw [ae_iff]
      simp only [not_lt]
      exact he
    apply Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
    filter_upwards [hae] with x hx
    simpa only [Real.norm_eq_abs,Real.abs_exp,Real.exp_le_one_iff,neg_nonpos] using mul_nonneg hθ hx.le
  rw [law,integral_add_measure ht.smul_measure_nnreal (integrable_dirac (by simp)).smul_measure_nnreal,
    integral_smul_nnreal_measure,integral_smul_nnreal_measure,integral_dirac,Exponential.integral_eq hr]
  simp_rw [pair]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hpos)]
  simp only [mul_zero,Real.exp_zero,NNReal.smul_def,smul_eq_mul,unitInterval.coe_toNNReal,unitInterval.coe_symm_eq,neg_div_neg_eq,neg_zero,mul_one]
  ring

theorem of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} (hm : Measurable W) (hn : ∀ z, 0 ≤ W z) (b : unitInterval) {r : ℝ} (hr : 0 < r)
    (htail : ∀ t : ℝ≥0, P.real {w | (t:ℝ) < W w} = (b:ℝ)*Real.exp (-(r*t))) :
    HasLaw W (law b r) P := by
  let := probability b hr
  let := isProbabilityMeasure_expMeasure hr
  have hmP : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hm.aemeasurable
  refine ⟨hm.aemeasurable,Measure.ext_of_Iic _ _ (fun t => ?_)⟩
  by_cases ht : 0 ≤ t
  · rw [← ofReal_measureReal,← ofReal_measureReal (μ := law b r),
      ← compl_Ioi,probReal_compl_eq_one_sub measurableSet_Ioi,probReal_compl_eq_one_sub measurableSet_Ioi,
      rightTail b hr ht,measureReal_def,Measure.map_apply hm measurableSet_Ioi]
    exact congrArg (fun y : ℝ => ENNReal.ofReal (1-y)) (htail ⟨t,ht⟩)
  · have hneg : t < 0 := lt_of_not_ge ht
    have he : W ⁻¹' Iic t = ∅ := Set.eq_empty_of_forall_notMem (fun w h => hneg.not_ge ((hn w).trans h))
    have hz : expMeasure r (Iic t) = 0 := by
      rw [← ofReal_measureReal,← cdf_eq_real,cdf_expMeasure_eq hr,if_neg ht,ENNReal.ofReal_zero]
    rw [Measure.map_apply hm measurableSet_Iic,he,measure_empty,law,Measure.add_apply,
      Measure.smul_apply,Measure.smul_apply,hz,show Measure.dirac (0:ℝ) (Iic t) = 0 by simp [ht],smul_zero,smul_zero,add_zero]

theorem moment (b : unitInterval) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∫ x, x^(n+1) ∂law b r = (b:ℝ) * ((n+1).factorial / r^(n+1)) := by
  unfold law
  rw [integral_add_measure ((Exponential.integrable_power hr (n+1)).smul_measure_nnreal)
      ((integrable_dirac (by simp)).smul_measure_nnreal)]
  simp [integral_smul_nnreal_measure,Exponential.moment hr,NNReal.smul_def,smul_eq_mul]

theorem mean (b : unitInterval) {r : ℝ} (hr : 0 < r) :
    ∫ x, x ∂law b r = (b:ℝ)/r := by
  simpa [div_eq_mul_inv] using moment b hr 0

theorem variance_eq (b : unitInterval) {r : ℝ} (hr : 0 < r) :
    variance id (law b r) = (b:ℝ)*(2-b)/r^2 := by
  let := probability b hr
  have h2 : Integrable (fun x : ℝ => x^2) (law b r) :=
    ((Exponential.integrable_power hr 2).smul_measure_nnreal).add_measure ((integrable_dirac (by simp)).smul_measure_nnreal)
  have hL := (memLp_two_iff_integrable_sq (μ := law b r) measurable_id.aestronglyMeasurable).mpr h2
  rw [variance_eq_sub hL]
  change (∫ x, x^2 ∂law b r)-(∫ x, x ∂law b r)^2 = _
  rw [mean b hr,moment b hr 1]
  norm_num
  ring

end LeanQueueingTheory.Probability.ZeroInflatedExponential

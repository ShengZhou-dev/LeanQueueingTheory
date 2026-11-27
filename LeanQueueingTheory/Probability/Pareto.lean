import Mathlib.Probability.Distributions.Pareto
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pareto moments and their precise existence threshold (course definition 2.9)

A positive scale and shape always define a probability measure. Finite mean and
finite variance impose additional thresholds. Non-integrable Bochner integrals
are not interpreted as expectations equal to zero.
-/
namespace LeanQueueingTheory.Probability.Pareto
open MeasureTheory ProbabilityTheory Set Real

structure Parameters where
  scale : ℝ
  shape : ℝ
  scale_pos : 0 < scale
  shape_pos : 0 < shape

noncomputable def law (p : Parameters) : Measure ℝ := paretoMeasure p.scale p.shape

instance (p : Parameters) : IsProbabilityMeasure (law p) :=
  isProbabilityMeasure_paretoMeasure p.scale_pos p.shape_pos

theorem survival (p : Parameters) {t : ℝ} (ht : p.scale ≤ t) :
    (law p).real (Ioi t) = p.scale ^ p.shape / t ^ p.shape := by
  have htpos : 0 < t := p.scale_pos.trans_le ht
  have hi : (law p).real (Ioi t) = ∫ x in Ioi t, paretoPDFReal p.scale p.shape x := by
    rw [law, paretoMeasure, measureReal_def, withDensity_apply _ measurableSet_Ioi]
    exact (integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun x => paretoPDFReal_nonneg p.scale_pos.le p.shape_pos.le x))
      (by fun_prop)).symm
  rw [hi]
  have he : (∫ x in Ioi t, paretoPDFReal p.scale p.shape x) =
      ∫ x in Ioi t, (p.shape * p.scale ^ p.shape) * x ^ (-(p.shape + 1)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [paretoPDFReal, if_pos (ht.trans hx.le)]
  rw [he, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith [p.shape_pos]) htpos]
  rw [show -(p.shape + 1) + 1 = -p.shape by ring, rpow_neg htpos.le]
  field_simp [p.shape_pos.ne']

theorem cdf_eq (p : Parameters) (t : ℝ) :
    cdf (law p) t = if p.scale ≤ t then 1 - p.scale ^ p.shape / t ^ p.shape else 0 := by
  by_cases ht : p.scale ≤ t
  · rw [if_pos ht]
    have h := probReal_compl_eq_one_sub (μ := law p) (s := Ioi t) measurableSet_Ioi
    rw [compl_Ioi, ← cdf_eq_real, survival p ht] at h
    exact h
  · rw [if_neg ht, law, cdf_paretoMeasure_eq_integral p.scale_pos p.shape_pos]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    simp [paretoPDFReal, not_le.mpr (hx.trans_lt (lt_of_not_ge ht))]

private theorem weighted_density (p : Parameters) (q x : ℝ) :
    x ^ q * (paretoPDF p.scale p.shape x).toReal =
      (Ici p.scale).indicator
        (fun y => (p.shape * p.scale ^ p.shape) * y ^ (q - (p.shape + 1))) x := by
  have hs := p.shape_pos
  have ht := p.scale_pos
  by_cases hx : p.scale ≤ x
  · have hxpos : 0 < x := p.scale_pos.trans_le hx
    rw [paretoPDF_of_le hx, ENNReal.toReal_ofReal (by positivity),
      indicator_of_mem (show x ∈ Ici p.scale from hx)]
    rw [show q - (p.shape + 1) = q + (-(p.shape + 1)) by ring, rpow_add hxpos]
    ring
  · rw [paretoPDF_of_lt (lt_of_not_ge hx), ENNReal.toReal_zero, mul_zero,
      indicator_of_notMem (show x ∉ Ici p.scale from hx)]

theorem integrable_rpow_iff (p : Parameters) (q : ℝ) :
    Integrable (fun x : ℝ => x ^ q) (law p) ↔ q < p.shape := by
  have hm : Measurable (paretoPDF p.scale p.shape) :=
    (measurable_paretoPDFReal p.scale p.shape).ennreal_ofReal
  rw [law, paretoMeasure, integrable_withDensity_iff hm (by simp [paretoPDF])]
  simp_rw [weighted_density p q]
  rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  change Integrable (fun x : ℝ => (p.shape * p.scale ^ p.shape) *
    x ^ (q - (p.shape + 1))) (volume.restrict (Ioi p.scale)) ↔ _
  have hc : p.shape * p.scale ^ p.shape ≠ 0 :=
    mul_ne_zero p.shape_pos.ne' (rpow_pos_of_pos p.scale_pos _).ne'
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc)]
  change IntegrableOn (fun x : ℝ => x ^ (q - (p.shape + 1))) (Ioi p.scale) ↔ _
  rw [integrableOn_Ioi_rpow_iff p.scale_pos]
  constructor <;> intro h <;> linarith

theorem moment_rpow (p : Parameters) {q : ℝ} (hq : q < p.shape) :
    ∫ x : ℝ, x ^ q ∂law p = p.shape * p.scale ^ q / (p.shape - q) := by
  have hm : Measurable (paretoPDF p.scale p.shape) :=
    (measurable_paretoPDFReal p.scale p.shape).ennreal_ofReal
  rw [law, paretoMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (by simp [paretoPDF])]
  simp only [smul_eq_mul]
  simp_rw [mul_comm ((paretoPDF p.scale p.shape _).toReal), weighted_density p q]
  rw [integral_indicator measurableSet_Ici, integral_const_mul, integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by linarith : q - (p.shape + 1) < -1) p.scale_pos]
  rw [show q - (p.shape + 1) + 1 = q - p.shape by ring]
  have hp : p.scale ^ p.shape * p.scale ^ (q - p.shape) = p.scale ^ q := by
    rw [← rpow_add p.scale_pos]
    congr 1
    ring
  have hd : p.shape - q ≠ 0 := (sub_pos.mpr hq).ne'
  have hd' : q - p.shape ≠ 0 := (sub_neg.mpr hq).ne
  field_simp
  have hscaled := congrArg (fun z => p.shape * (p.shape - q) * z) hp
  nlinarith [hscaled]

theorem integrable_mean_iff (p : Parameters) :
    Integrable (fun x : ℝ => x) (law p) ↔ 1 < p.shape := by
  simpa using integrable_rpow_iff p 1

theorem mean (p : Parameters) (h : 1 < p.shape) :
    ∫ x : ℝ, x ∂law p = p.shape * p.scale / (p.shape - 1) := by
  simpa using moment_rpow p h

theorem integrable_sq_iff (p : Parameters) :
    Integrable (fun x : ℝ => x ^ 2) (law p) ↔ 2 < p.shape := by
  simpa only [rpow_two] using integrable_rpow_iff p 2

theorem variance_eq (p : Parameters) (h : 2 < p.shape) :
    variance (fun x : ℝ => x) (law p) =
      p.shape * p.scale ^ 2 / ((p.shape - 1)^2 * (p.shape - 2)) := by
  have hm : MemLp (fun x : ℝ => x) 2 (law p) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      ((integrable_sq_iff p).mpr h)
  rw [variance_eq_sub hm]
  change (∫ x : ℝ, x ^ 2 ∂law p) - (∫ x : ℝ, x ∂law p)^2 = _
  have h2 : ∫ x : ℝ, x ^ 2 ∂law p = p.shape * p.scale ^ 2 / (p.shape - 2) := by
    simpa only [rpow_two] using moment_rpow p h
  rw [h2, mean p (by linarith)]
  have h1 : p.shape - 1 ≠ 0 := by linarith
  have h2' : p.shape - 2 ≠ 0 := by linarith
  field_simp
  ring

end LeanQueueingTheory.Probability.Pareto

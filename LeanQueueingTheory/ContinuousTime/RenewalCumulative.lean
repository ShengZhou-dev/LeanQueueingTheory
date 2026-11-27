import LeanQueueingTheory.ContinuousTime.RenewalTent
import LeanQueueingTheory.ContinuousTime.RenewalTailMoments

/-! # Integrated tails in the renewal convolution calculus -/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory Set Filter
open scoped MeasureTheory Topology ENNReal

noncomputable def cumulative (M : Measure ℝ) (t : ℝ) := M.real (Iic t)

theorem cumulative_conv (A : Measure ℝ) {B : Measure ℝ} (hB : HalfLine B) (t : ℝ) :
    cumulative (A ∗ B) t = reward A (cumulative B) t := by
  let := locally_finite_Iic hB.finite
  have m : Measurable (fun x : ℝ => B (Iic x)) :=
    (show Monotone (fun x : ℝ => B (Iic x)) from fun _ _ h => measure_mono (Iic_subset_Iic.mpr h)).measurable
  rw [cumulative, measureReal_def, convolution_Iic, reward, integral_eq_lintegral_of_nonneg_ae (f := fun s => cumulative B (t-s))
    (.of_forall fun _ => measureReal_nonneg) ((m.comp (measurable_const.sub measurable_id)).ennreal_toReal.aestronglyMeasurable)]
  simp only [cumulative,measureReal_def,ENNReal.ofReal_toReal (hB.finite _).ne]

theorem cumulative_calendar : cumulative calendar = ramp := by
  funext t
  simp [cumulative,measureReal_def,calendar_Iic,ramp,ENNReal.toReal_ofReal']

noncomputable def rampSquare (t : ℝ) := (ramp t)^2/2
noncomputable def rampCube (t : ℝ) := (ramp t)^3/6

theorem causal_rampSquare : Causal rampSquare := ⟨(causal_ramp.continuous.pow 2).div_const 2,
  fun _ h => by simp [rampSquare,causal_ramp.before _ h]⟩

theorem calendar_ramp : reward calendar ramp = rampSquare := by
  funext t
  by_cases h : 0 ≤ t
  · rw [← cumulative_calendar, ← cumulative_conv calendar calendar_halfLine, cumulative, measureReal_def,
      calendar_square h, ENNReal.toReal_ofReal (by positivity), rampSquare,ramp,max_eq_left h]
  · rw [(calendar_halfLine.causal_reward causal_ramp).before _ (lt_of_not_ge h),
      causal_rampSquare.before _ (lt_of_not_ge h)]

theorem calendar_rampSquare : reward calendar rampSquare = rampCube := by
  funext t
  by_cases ht : 0 ≤ t
  · change (∫ x in Ici 0, rampSquare (t-x)) = _
    rw [← integral_indicator measurableSet_Ici]
    have cut (x : ℝ) : (Ici 0).indicator (fun x => rampSquare (t-x)) x =
        (Icc 0 t).indicator (fun x => (t-x)^2/2) x := by
      by_cases hx : 0 ≤ x
      · by_cases hy : x ≤ t
        · simp [hx,hy,rampSquare,ramp]
        · simp [hx,hy,causal_rampSquare.before _ (sub_neg.mpr (lt_of_not_ge hy))]
      · simp [hx]
    simp_rw [cut]
    rw [integral_indicator measurableSet_Icc, ← restrict_Ioc_eq_restrict_Icc,
      ← intervalIntegral.integral_of_le ht, ← show (fun x : ℝ => (t-x)^2/2) =
        (fun x => (fun y : ℝ => y^2/2) (t-x)) from rfl,
      intervalIntegral.integral_comp_sub_left (fun y : ℝ => y^2/2) t, sub_self,sub_zero,
      intervalIntegral.integral_div, integral_pow]
    simp [rampCube,ramp,max_eq_left ht]
    ring
  · simp [rampCube,causal_ramp.before _ (lt_of_not_ge ht),
      (calendar_halfLine.causal_reward causal_rampSquare).before _ (lt_of_not_ge ht)]

theorem cumulative_tail (R : Measure ℝ) [IsFiniteMeasure R] (hr : ∀ᵐ x ∂R, 0 ≤ x) :
    cumulative (tailMeasure R) = fun t => R.real univ*ramp t-reward R ramp t := by
  let hR : HalfLine R := ⟨hr, fun _ => measure_lt_top ..⟩
  have rc := hR.conv calendar_halfLine
  funext t
  have eq := congrArg (fun M : Measure ℝ => M (Iic t)) (calendar_split_finite R hr)
  change (R univ • calendar) (Iic t) = (R ∗ calendar + tailMeasure R) (Iic t) at eq
  rw [Measure.smul_apply, smul_eq_mul, Measure.add_apply] at eq
  have fin := ENNReal.mul_ne_top (measure_ne_top R univ) (calendar_halfLine.finite t).ne
  have gf := (ENNReal.add_ne_top.mp (eq.symm.trans_ne fin)).2
  have e := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (rc.finite t).ne gf] at e
  change R.real univ*cumulative calendar t = cumulative (R ∗ calendar) t + cumulative (tailMeasure R) t at e
  rw [cumulative_conv R calendar_halfLine,cumulative_calendar] at e
  linarith

theorem residual_reward (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ x ∂μ, 0 < x)
    (hi : Integrable (fun x : ℝ => x) μ) (hm : 0 < ∫ x, x ∂μ) {f : ℝ → ℝ} (hf : Causal f) :
    reward (visits μ) (reward (EquilibriumInterval.residualLaw μ) f) =
      fun t => (∫ x, x ∂μ)⁻¹ * reward calendar f t := by
  let R := EquilibriumInterval.residualLaw μ
  let : IsProbabilityMeasure R := EquilibriumInterval.residual_probability μ hp hi hm
  have hR : HalfLine R := ⟨residual_nonneg μ, fun _ => measure_lt_top ..⟩
  funext t
  rw [← (visits_halfLine μ hp).reward_conv hR hf, equilibrium_intensity μ hp hi hm, reward,
    integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hm.le,smul_eq_mul]
  rfl

end LeanQueueingTheory.ContinuousTime.Renewal

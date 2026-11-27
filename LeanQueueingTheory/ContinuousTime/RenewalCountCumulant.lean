import LeanQueueingTheory.ContinuousTime.RenewalCumulative
import LeanQueueingTheory.ContinuousTime.RenewalTripleMeasure
import LeanQueueingTheory.ContinuousTime.RenewalShortWindow

/-! # Finite-horizon third cumulant of a delayed renewal count -/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal

namespace DelayedStream
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem count_cumulant {R μ : Measure ℝ} [IsProbabilityMeasure R] [IsProbabilityMeasure μ]
    (S : DelayedStream P R μ) (hr : ∀ᵐ x ∂R, 0 ≤ x) (hp : ∀ᵐ x ∂μ, 0 < x) (t : ℝ) :
    let U := visits μ
    let m := Renewal.cumulative (R ∗ U) t
    let q := Renewal.cumulative ((R ∗ U) ∗ U) t
    let j := Renewal.cumulative (((R ∗ U) ∗ U) ∗ U) t
    centralMoment (fun ω => ((S.epochs ω).count t : ℝ)) 3 P =
      6*j-6*q+m-3*m*(2*q-m)+2*m^3 := by
  let X := fun ω => ((S.epochs ω).count t : ℝ)
  let V := fun k : ℕ => ∫⁻ ω, ((S.epochs ω).count t : ℝ≥0∞)^k ∂P
  let U := visits μ
  let M := R ∗ U
  have u := visits_halfLine μ hp
  have r : HalfLine R := ⟨hr, fun _ => measure_lt_top ..⟩
  have f1 := ((r.conv u).finite t).ne
  have f2 := (((r.conv u).conv u).finite t).ne
  have f3 := ((((r.conv u).conv u).conv u).finite t).ne
  have one : V 1 = M (Iic t) := by simpa only [V,pow_one] using S.count_mean_measure t
  have two : V 2 + M (Iic t) = 2*(M ∗ U) (Iic t) := S.count_second_measure t
  have three : V 3 + 3*V 2 + 2*M (Iic t) = 6*((M ∗ U) ∗ U) (Iic t) := S.count_third_measure t
  have v1 := one.trans_ne f1
  have v2 := (ENNReal.add_ne_top.mp (two.trans_ne (ENNReal.mul_ne_top (by norm_num) f2))).1
  have v3 := (ENNReal.add_ne_top.mp (ENNReal.add_ne_top.mp
    (three.trans_ne (ENNReal.mul_ne_top (by norm_num) f3))).1).1
  have mx : Measurable X := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
    (Epochs.measurable_count S.measurable_epochs (measurable_const (a := t)))
  have repr (k : ℕ) (h : V k ≠ ∞) :
      Integrable (fun ω => X ω ^ k) P ∧ (∫ ω, X ω ^ k ∂P) = (V k).toReal := by
    have nn := ae_of_all P fun ω => pow_nonneg (Nat.cast_nonneg ((S.epochs ω).count t) (α := ℝ)) k
    have e : (∫⁻ ω, ENNReal.ofReal (X ω ^ k) ∂P) = V k := by
      simp [X,V,ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    refine ⟨(lintegral_ofReal_ne_top_iff_integrable (mx.pow_const k).aestronglyMeasurable nn).mp (e.trans_ne h),?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae nn (mx.pow_const k).aestronglyMeasurable, e]
  obtain ⟨i1,e1⟩ := repr 1 v1
  obtain ⟨i2,e2⟩ := repr 2 v2
  obtain ⟨i3,e3⟩ := repr 3 v3
  simp only [pow_one] at i1 e1
  have ce := central_three i1 i2 i3
  dsimp only at ce ⊢
  rw [e1,e2,e3,one] at ce
  have k2 := congrArg ENNReal.toReal two
  have k3 := congrArg ENNReal.toReal three
  rw [ENNReal.toReal_add v2 f1, ENNReal.toReal_mul,ENNReal.toReal_ofNat] at k2
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨v3,ENNReal.mul_ne_top (by norm_num) v2⟩)
      (ENNReal.mul_ne_top (by norm_num) f1), ENNReal.toReal_add v3 (ENNReal.mul_ne_top (by norm_num) v2),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at k3
  norm_num only [ENNReal.toReal_ofNat] at k3
  change centralMoment X 3 P = 6*(((M ∗ U) ∗ U) (Iic t)).toReal-6*((M ∗ U) (Iic t)).toReal+
    (M (Iic t)).toReal-3*(M (Iic t)).toReal*(2*((M ∗ U) (Iic t)).toReal-(M (Iic t)).toReal)+2*(M (Iic t)).toReal^3
  rw [ce]
  linear_combination k3 - (3+3*(M (Iic t)).toReal)*k2

end DelayedStream

theorem equilibrium_count_cumulant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (S : DelayedStream P (EquilibriumInterval.residualLaw μ) μ)
    (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ) (hm : 0 < ∫ x, x ∂μ) (t : ℝ) :
    let U := visits μ
    let c := (∫ x, x ∂μ)⁻¹
    let q := reward U ramp t
    let j := reward (U ∗ U) ramp t
    let m := c*ramp t
    centralMoment (fun ω => ((S.epochs ω).count t : ℝ)) 3 P =
      6*c*j-6*c*q+m-3*m*(2*c*q-m)+2*m^3 := by
  let R := EquilibriumInterval.residualLaw μ
  let U := visits μ
  let c := (∫ x, x ∂μ)⁻¹
  let : IsProbabilityMeasure R := EquilibriumInterval.residual_probability μ hp hi hm
  have h := S.count_cumulant (residual_nonneg μ) hp t
  have u := visits_halfLine μ hp
  have e : ∀ y, cumulative (R ∗ U) y = c*ramp y := by
    intro y
    rw [Measure.conv_comm, equilibrium_intensity μ hp hi hm, cumulative, measureReal_def,
      Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hm.le]
    exact congrArg (c*·) (congrFun cumulative_calendar y)
  have r : HalfLine R := ⟨residual_nonneg μ, fun _ => measure_lt_top ..⟩
  let := locally_finite_Iic u.finite
  have pair : ∀ y, cumulative ((R ∗ U) ∗ U) y = c*reward U ramp y := by
    intro y
    rw [Measure.conv_comm, cumulative_conv U (r.conv u), funext e,reward_const_mul]
  have triple : cumulative (((R ∗ U) ∗ U) ∗ U) t = c*reward (U ∗ U) ramp t := by
    rw [Measure.conv_comm, cumulative_conv U ((r.conv u).conv u),funext pair,reward_const_mul,
      u.reward_conv u causal_ramp]
  dsimp only at h ⊢
  rw [triple,pair,e] at h
  linear_combination h

end LeanQueueingTheory.ContinuousTime.Renewal

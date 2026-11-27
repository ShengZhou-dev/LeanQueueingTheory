import LeanQueueingTheory.ContinuousTime.RenewalCountCumulant
import LeanQueueingTheory.ContinuousTime.RenewalDispersion

/-! # Long-window third central moment of equilibrium renewal counts

The two integrated tails of the equilibrium delay account for the regular
terms. The averaged mixed difference cancels the local oscillation that
can persist for lattice laws.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal Topology

private theorem twice_integrated_tail (R : Measure ℝ) [IsProbabilityMeasure R] (hr : ∀ᵐ x ∂R, 0 ≤ x)
    [IsFiniteMeasure (tailMeasure R)] :
    cumulative (tailMeasure (tailMeasure R)) = fun t =>
      (tailMeasure R).real univ*ramp t - (rampSquare t-reward R rampSquare t) := by
  let G := tailMeasure R
  have hg : HalfLine G := ⟨tailMeasure_nonneg R, fun _ => measure_lt_top ..⟩
  have hR : HalfLine R := ⟨hr, fun _ => measure_lt_top ..⟩
  have g : cumulative G = fun t => ramp t-reward R ramp t := by
    simpa [G] using cumulative_tail R hr
  have e (t : ℝ) : reward G ramp t = rampSquare t-reward R rampSquare t := by
    rw [← cumulative_calendar, ← cumulative_conv G calendar_halfLine, Measure.conv_comm, cumulative_conv calendar hg,
      g, calendar_halfLine.reward_sub causal_ramp (hR.causal_reward causal_ramp),
      calendar_halfLine.exchange hR causal_ramp,calendar_ramp]
  exact (cumulative_tail G hg.nonneg).trans (funext fun t => by rw [e])

private theorem tail_constants (R : Measure ℝ) [IsProbabilityMeasure R] (hr : ∀ᵐ x ∂R, 0 ≤ x)
    (ir : Integrable (fun x : ℝ => x) R) (ir₂ : Integrable (fun x : ℝ => x^2) R) :
    let G := tailMeasure R
    let H := tailMeasure G
    G univ = ENNReal.ofReal (∫ x, x ∂R) ∧ H univ = ENNReal.ofReal ((∫ x, x^2 ∂R)/2) := by
  have h := tail_power R hr 1 ir₂
  simp only [pow_one] at h
  dsimp only
  rw [tailMeasure_mass R hr, ← ofReal_integral_eq_lintegral_ofReal ir hr,
    tailMeasure_mass (tailMeasure R) (tailMeasure_nonneg R),
    ← ofReal_integral_eq_lintegral_ofReal h.1 (tailMeasure_nonneg R),h.2]
  norm_num

theorem equilibrium_count_third_delay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (S : DelayedStream P (EquilibriumInterval.residualLaw μ) μ)
    (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ) (hm : 0 < ∫ x, x ∂μ)
    (ir : Integrable (fun x : ℝ => x) (EquilibriumInterval.residualLaw μ))
    (ir₂ : Integrable (fun x : ℝ => x^2) (EquilibriumInterval.residualLaw μ)) :
    let c := (∫ x, x ∂μ)⁻¹
    let a := ∫ x, x ∂EquilibriumInterval.residualLaw μ
    let b := (∫ x, x^2 ∂EquilibriumInterval.residualLaw μ)/2
    Tendsto (fun t => centralMoment (fun ω => ((S.epochs ω).count t : ℝ)) 3 P /
      (∫ ω, ((S.epochs ω).count t : ℝ) ∂P)) atTop (𝓝 (1-6*c*a+12*c^2*a^2-6*c^2*b)) := by
  let U := visits μ
  let R := EquilibriumInterval.residualLaw μ
  let G := tailMeasure R
  let H := tailMeasure G
  let c := (∫ x, x ∂μ)⁻¹
  let a := ∫ x, x ∂R
  let b := (∫ x, x^2 ∂R)/2
  let : IsProbabilityMeasure R := EquilibriumInterval.residual_probability μ hp hi hm
  have hr : ∀ᵐ x ∂R, 0 ≤ x := residual_nonneg μ
  obtain ⟨gf,hf⟩ := tail_constants R hr ir ir₂
  let : IsFiniteMeasure G := ⟨gf.trans_lt ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure H := ⟨hf.trans_lt ENNReal.ofReal_lt_top⟩
  have ga : G.real univ = a := (congrArg ENNReal.toReal gf).trans (ENNReal.toReal_ofReal (integral_nonneg_of_ae hr))
  have hb : H.real univ = b := (congrArg ENNReal.toReal hf).trans (ENNReal.toReal_ofReal (by
    apply div_nonneg (integral_nonneg fun x => sq_nonneg x); norm_num))
  have u : HalfLine U := visits_halfLine μ hp
  have r : HalfLine R := ⟨hr, fun _ => measure_lt_top ..⟩
  have g : HalfLine G := ⟨tailMeasure_nonneg R, fun _ => measure_lt_top ..⟩
  have h : HalfLine H := ⟨tailMeasure_nonneg G, fun _ => measure_lt_top ..⟩
  let q := reward U ramp
  let q₂ := reward U rampSquare
  let j := reward (U ∗ U) ramp
  let A := reward U (cumulative G)
  let B := reward U (cumulative H)
  let p := meanMixed R q
  let J := meanMixed R j
  have gc : cumulative G = fun t => ramp t-reward R ramp t := by simpa [G] using cumulative_tail R hr
  have hc : cumulative H = fun t => a*ramp t-(rampSquare t-reward R rampSquare t) := by
    simpa only [← ga] using twice_integrated_tail R hr
  have rate₁ : reward U (reward R ramp) = fun t => c*rampSquare t := by
    rw [residual_reward μ hp hi hm causal_ramp,calendar_ramp]
  have rate₂ : reward U (reward R rampSquare) = fun t => c*rampCube t := by
    rw [residual_reward μ hp hi hm causal_rampSquare,calendar_rampSquare]
  have rq : reward R q = fun t => c*rampSquare t := (r.exchange u causal_ramp).trans rate₁
  have rq₂ : reward R q₂ = fun t => c*rampCube t := (r.exchange u causal_rampSquare).trans rate₂
  have rj : reward R j = fun t => c*q₂ t := by
    have eq : j = reward U q := funext (u.reward_conv u causal_ramp)
    rw [eq,r.exchange u (u.causal_reward causal_ramp),rq]
    exact funext fun t => reward_const_mul c U rampSquare t
  have ap (t : ℝ) : A t = q t-c*rampSquare t := by
    dsimp only [A]
    rw [gc,u.reward_sub causal_ramp (r.causal_reward causal_ramp),rate₁]
  have bp (t : ℝ) : B t = a*q t-(q₂ t-c*rampCube t) := by
    dsimp only [B]
    rw [hc,u.reward_sub (causal_ramp.const_mul a) (causal_rampSquare.sub (r.causal_reward causal_rampSquare)),
      reward_const_mul, u.reward_sub causal_rampSquare (r.causal_reward causal_rampSquare),rate₂]
  have pe (t : ℝ) : p t = A t-c*a*ramp t+c*cumulative H t := by
    dsimp only [p,meanMixed]
    rw [rq,reward_const_mul,ap,hc]
    ring
  have je (t : ℝ) : J t = j t-2*c*q₂ t+c^2*rampCube t := by
    dsimp only [J,meanMixed]
    rw [rj,reward_const_mul,rq₂]
    ring
  let := locally_finite_Iic u.finite
  have element (M : Measure ℝ) [IsFiniteMeasure M] (m : HalfLine M) :
      Tendsto (fun t => reward U (cumulative M) t/t) atTop (𝓝 (M.real univ*c)) := by
    have eq (t) : reward U (cumulative M) t = (M ∗ U).real (Iic t) := by
      rw [← cumulative_conv U m,Measure.conv_comm,cumulative]
    simp_rw [eq]
    exact elementary_renewal_convolution μ hp hi hm M m.nonneg
  have la : Tendsto (fun t => A t/t) atTop (𝓝 (a*c)) := ga ▸ element G g
  have lb : Tendsto (fun t => B t/t) atTop (𝓝 (b*c)) := hb ▸ element H h
  have lh : Tendsto (cumulative H) atTop (𝓝 b) := hb ▸
    (ENNReal.tendsto_toReal (measure_ne_top H univ)).comp (tendsto_measure_Iic_atTop H)
  have lp : Tendsto (fun t => J t/t-c*p t) atTop (𝓝 0) := indexed_mean_mixed μ R hp hi hm hr ir ir₂
  have final := (((tendsto_const_nhds (x := (1:ℝ))).add (la.const_mul (12*c*a-6))).sub
    (lb.const_mul (12*c))).add ((lp.add (lh.const_mul (c^2))).const_mul 6)
  have val : 1+(12*c*a-6)*(a*c)-12*c*(b*c)+6*(0+c^2*b) = 1-6*c*a+12*c^2*a^2-6*c^2*b := by ring
  rw [val] at final
  apply final.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [equilibrium_count_mean μ S hp hi hm ht.le, equilibrium_count_cumulant μ S hp hi hm]
  change 1+(12*c*a-6)*(A t/t)-12*c*(B t/t)+6*(J t/t-c*p t+c^2*cumulative H t) =
    (6*c*j t-6*c*q t+c*ramp t-3*(c*ramp t)*(2*c*q t-c*ramp t)+2*(c*ramp t)^3)/(c*t)
  rw [je,pe,bp,ap]
  simp only [rampCube,rampSquare,ramp,max_eq_left ht.le]
  have cp : 0 < c := inv_pos.mpr hm
  field_simp [ht.ne',cp.ne']
  ring

/-- The third central moment divided by the expected equilibrium count, with
the coefficient written in a form that also applies to deterministic gaps. -/
theorem equilibrium_third_index_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (S : DelayedStream P (EquilibriumInterval.residualLaw μ) μ)
    (hp : ∀ᵐ x ∂μ, 0 < x) (h₃ : MemLp id 3 μ) :
    let m := ∫ x, x ∂μ
    Tendsto (fun t => centralMoment (fun ω => ((S.epochs ω).count t : ℝ)) 3 P /
      (∫ ω, ((S.epochs ω).count t : ℝ) ∂P)) atTop
      (𝓝 (3*(variance id μ/m^2)^2-centralMoment id 3 μ/m^3)) := by
  let m := ∫ x, x ∂μ
  have hi : Integrable (fun x : ℝ => x) μ := h₃.integrable (by norm_num)
  have hm : 0 < m := by
    apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hi).mpr
    rw [measure_congr (s := Function.support (fun x : ℝ => x)) (t := univ)
      (hp.mono fun _ hx => propext (iff_true_intro hx.ne')),measure_univ]
    exact zero_lt_one
  have two : MemLp id 2 μ := h₃.mono_exponent (by norm_num)
  have ir₂ : Integrable (fun x : ℝ => x^2) μ := two.integrable_sq
  have ir₃ : Integrable (fun x : ℝ => x^3) μ := by
    apply (integrable_norm_iff (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^3) μ)).mp
    simpa only [id_eq,norm_pow] using h₃.integrable_norm_pow' (p := 3)
  obtain ⟨I,E⟩ := EquilibriumInterval.residual_mean μ (hp.mono fun _ h => h.le) hi hm ir₂
  obtain ⟨I₂,E₂⟩ := residual_second μ hp hi hm ir₃
  have lim := equilibrium_count_third_delay μ S hp hi hm I I₂
  dsimp only at lim ⊢
  rw [E,E₂] at lim
  convert lim using 2
  rw [variance_eq_sub two, DelayedStream.central_three (X := id) hi ir₂ ir₃]
  simp only [Pi.pow_apply,id_eq]
  change 3*(((∫ x, x^2 ∂μ)-m^2)/m^2)^2-((∫ x, x^3 ∂μ)-3*m*(∫ x, x^2 ∂μ)+2*m^3)/m^3 = _
  change _ = 1-6*m⁻¹*((∫ x, x^2 ∂μ)/(2*m))+12*m⁻¹^2*((∫ x, x^2 ∂μ)/(2*m))^2-
    6*m⁻¹^2*((∫ x, x^3 ∂μ)/(3*m)/2)
  field_simp [hm.ne']
  ring

/-- Textbook equation (2.2.12), in coefficient-of-variation and skewness
notation when the gap variance is positive. -/
theorem equilibrium_skewness_index_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (S : DelayedStream P (EquilibriumInterval.residualLaw μ) μ)
    (hp : ∀ᵐ x ∂μ, 0 < x) (h₃ : MemLp id 3 μ) (hv : 0 < variance id μ) :
    let σ := Real.sqrt (variance id μ)
    let C := σ/(∫ x, x ∂μ)
    let Sk := centralMoment id 3 μ/σ^3
    Tendsto (fun t => centralMoment (fun ω => ((S.epochs ω).count t : ℝ)) 3 P /
      (∫ ω, ((S.epochs ω).count t : ℝ) ∂P)) atTop (𝓝 (3*C^4-Sk*C^3)) := by
  have lim := equilibrium_third_index_limit μ S hp h₃
  dsimp only at lim ⊢
  convert lim using 2
  rw [div_pow,div_pow,div_pow,show Real.sqrt (variance id μ)^4 = (variance id μ)^2 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hv.le]]
  field_simp [(Real.sqrt_pos.mpr hv).ne']

end LeanQueueingTheory.ContinuousTime.Renewal

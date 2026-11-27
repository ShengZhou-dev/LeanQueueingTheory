import LeanQueueingTheory.Queue.StationaryWorkload

/-! # FCFS waiting transform with repeated independent vacations
The server works off positive virtual waiting time at unit speed.
Every return to zero starts a fresh vacation. The boundary flux accounts
for these renewals, while ordinary arrivals add independent service times.
-/
namespace LeanQueueingTheory.Queue.VacationWorkload
open MeasureTheory Real StationaryWorkload
open scoped NNReal

/-- Stationary workload balance allowing a fraction of time in standby at
zero. Vacation durations are sampled at vacation starts; the boundary rate
counts every vacation, including an empty vacation followed by a restart. -/
def WithStandby (W B V : Measure ℝ≥0) (r ν p : ℝ) : Prop :=
  ∀ F f : ℝ → ℝ, (∀ x, 0 ≤ x → HasDerivAt F (f x) x) →
    Integrable (fun w : ℝ≥0 => f w) W →
    Integrable (fun z : ℝ≥0 × ℝ≥0 => F (z.1 + (z.2 : ℝ)) - F z.1) (W.prod B) →
    Integrable (fun v : ℝ≥0 => F v - F 0) V →
    (∫ w : ℝ≥0, f w ∂W) - p*f 0 = r * (∫ z : ℝ≥0 × ℝ≥0, F (z.1+(z.2:ℝ))-F z.1 ∂W.prod B) +
      ν * ∫ v : ℝ≥0, F v-F 0 ∂V

def Stationary (W B V : Measure ℝ≥0) (r ν : ℝ) : Prop :=
  ∀ F f : ℝ → ℝ, (∀ x, 0 ≤ x → HasDerivAt F (f x) x) →
    Integrable (fun w : ℝ≥0 => f w) W →
    Integrable (fun z : ℝ≥0 × ℝ≥0 => F (z.1 + (z.2 : ℝ)) - F z.1) (W.prod B) →
    Integrable (fun v : ℝ≥0 => F v - F 0) V →
    (∫ w : ℝ≥0, f w ∂W) = r * (∫ z : ℝ≥0 × ℝ≥0, F (z.1+(z.2:ℝ))-F z.1 ∂W.prod B) +
      ν * ∫ v : ℝ≥0, F v-F 0 ∂V

variable (W B V : Measure ℝ≥0) [IsProbabilityMeasure W] [IsProbabilityMeasure B] [IsProbabilityMeasure V]
variable {r ν p : ℝ}

omit [IsProbabilityMeasure W] [IsProbabilityMeasure B] [IsProbabilityMeasure V] in
theorem no_standby (h : Stationary W B V r ν) : WithStandby W B V r ν 0 := by
  simpa only [WithStandby,zero_mul,sub_zero,Stationary] using h

omit [IsProbabilityMeasure V] in
theorem standby_rate (h : WithStandby W B V r ν p) (hs : Integrable (fun b : ℝ≥0 => (b:ℝ)) B)
    (hv : Integrable (fun v : ℝ≥0 => (v:ℝ)) V) : p + ν * mean V = 1-r*mean B := by
  have e := h id (fun _ => 1) (fun x _ => hasDerivAt_id x) (integrable_const _)
    (by simpa using hs.comp_snd W) (by simpa using hv)
  simp only [id_eq,add_sub_cancel_left,sub_zero,integral_const,probReal_univ,
    one_smul,integral_fun_snd] at e
  unfold mean
  linarith

theorem standby_balance (h : WithStandby W B V r ν p) {t : ℝ} (ht : 0 ≤ t) :
    lst W t * (t-r+r*lst B t) = p*t + ν * (1-lst V t) := by
  let F := fun x : ℝ => exp (-t*x)
  have hi (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] : Integrable (fun w : ℝ≥0 => F w) μ :=
    Integrable.of_bound (by dsimp [F]; fun_prop) 1 (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) w.coe_nonneg))
  have jump (z : ℝ≥0 × ℝ≥0) : F (z.1+(z.2:ℝ))-F z.1 = F z.1*F z.2-F z.1 := by
    simp [F,mul_add,exp_add,mul_comm]
  have hprod := (hi W).mul_prod (hi B)
  have hfst := (hi W).comp_fst B
  have e := h F (fun x => -t*F x) (fun x _ => by
    simpa [F,mul_comm] using ((hasDerivAt_id x).const_mul (-t)).exp) ((hi W).const_mul _)
    (by simp_rw [jump]; exact hprod.sub hfst) ((hi V).sub (integrable_const _))
  simp_rw [jump] at e
  rw [integral_const_mul,integral_sub hprod hfst,integral_prod_mul (fun x : ℝ≥0 => F x) (fun x : ℝ≥0 => F x), integral_fun_fst (fun x : ℝ≥0 => F x),
    integral_sub (hi V) (integrable_const _)] at e
  simp only [probReal_univ,one_smul,integral_const,F,mul_zero,exp_zero] at e
  unfold lst
  nlinarith

omit [IsProbabilityMeasure V] in
theorem renewal_rate (h : Stationary W B V r ν) (hs : Integrable (fun b : ℝ≥0 => (b:ℝ)) B)
    (hv : Integrable (fun v : ℝ≥0 => (v:ℝ)) V) : ν * mean V = 1-r*mean B := by
  simpa using standby_rate W B V (no_standby W B V h) hs hv

theorem balance (h : Stationary W B V r ν) {t : ℝ} (ht : 0 ≤ t) :
    lst W t * (t-r+r*lst B t) = ν * (1-lst V t) := by
  simpa using standby_balance W B V (no_standby W B V h) ht

/-- The independent-vacation residual factor multiplying the ordinary
P–K transform, for all positive Laplace parameters. -/
theorem decomposition (h : Stationary W B V r ν) (O : Measure ℝ≥0) [IsProbabilityMeasure O]
    (ordinary : StationaryWorkload.Stationary O B r) {t : ℝ} (ht : 0 < t)
    (hs : Integrable (fun b : ℝ≥0 => (b:ℝ)) B) (hv : Integrable (fun v : ℝ≥0 => (v:ℝ)) V)
    (meanV : 0 < mean V) (stable : r*mean B < 1) :
    lst W t = lst O t * ((1-lst V t)/(t * mean V)) := by
  have rate := renewal_rate W B V h hs hv
  have eq := balance W B V h ht.le
  have eqO := transform_balance O B ordinary ht.le
  rw [idle O B ordinary hs] at eqO
  have nonzero : t-r+r*lst B t ≠ 0 := fun hx => by
    rw [hx,mul_zero] at eqO
    exact (mul_pos ht (sub_pos.mpr stable)).ne' eqO.symm
  apply (mul_left_inj' nonzero).mp
  rw [eq,mul_right_comm,eqO,←rate]
  field_simp [ht.ne',meanV.ne']

end LeanQueueingTheory.Queue.VacationWorkload

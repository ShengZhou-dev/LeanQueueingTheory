import LeanQueueingTheory.Queue.ThresholdBusy
import LeanQueueingTheory.Queue.VacationDelayCount

/-! # Single and repeated vacation policies and the choice of duration

At single-vacation restarts the proportion of empty returns is the
zero-arrival probability. Repeated vacations have no intervening standby.
At fixed positive mean, the deterministic duration minimizes extra delay.
-/
namespace LeanQueueingTheory.Queue.VacationWorkload
open MeasureTheory ProbabilityTheory Real StationaryWorkload BatchDurations ThresholdPolicy ContinuousTime
open scoped NNReal
variable (V : Measure ℝ≥0) [IsProbabilityMeasure V]

theorem standby_delay_mean (p d : ℝ≥0) (hv : Integrable (fun x : ℝ≥0 => (x:ℝ)) V) (hm : 0<mean V)
    (h₂ : Integrable (fun x : ℝ≥0 => (x:ℝ)^2) V) :
    Integrable id (extraDelay V p d) ∧
    (∫ x, x ∂extraDelay V p d) = (d:ℝ)/(p+d)*(second V/(2*mean V)) := by
  have he := residual_service_mean V hv hm h₂
  have hi : Integrable (fun x : ℝ => x) (residual V) := he.1
  refine ⟨(integrable_dirac (by simp)).smul_measure_nnreal.add_measure hi.smul_measure_nnreal,?_⟩
  rw [extraDelay,integral_add_measure (integrable_dirac (by simp)).smul_measure_nnreal hi.smul_measure_nnreal,
    integral_smul_nnreal_measure,integral_smul_nnreal_measure,integral_dirac,he.2]
  simp [NNReal.smul_def]

theorem single_delay {r u p : ℝ≥0} (hr : 0<r) (hu : 0<u)
    (hv : Integrable (fun x : ℝ≥0 => (x:ℝ)) V) (hm : 0<mean V)
    (h₂ : Integrable (fun x : ℝ≥0 => (x:ℝ)^2) V)
    (idle : (r:ℝ)*p = (u:ℝ)*lst V r) {s : ℝ} (hs : 0<s) :
    Renewal.gapLST (extraDelay V p (vacationFraction V u)) s =
      ((r:ℝ)*(1-lst V s)+(lst V r)*s)/((lst V r+r*mean V)*s) ∧
    (∫ x, x ∂extraDelay V p (vacationFraction V u)) =
      (r:ℝ)*second V/(2*(lst V r+r*mean V)) := by
  have hr' : 0<(r:ℝ) := hr
  have hu' : 0<(u:ℝ) := hu
  have vp : 0≤lst V r := integral_nonneg (fun _ => (exp_pos _).le)
  have den := add_pos_of_nonneg_of_pos vp (mul_pos hr' hm)
  have idlep : (p:ℝ) = u*lst V r/r := by apply (eq_div_iff hr'.ne').mpr; linarith only [idle]
  rw [extra_transform V p _ hv hm hs,(standby_delay_mean V p _ hv hm h₂).2,fraction_coe V u hm,idlep]
  have e : (u:ℝ)*lst V r/r+u*mean V = u*(lst V r+r*mean V)/r := by field_simp
  rw [e]
  constructor <;> field_simp [hr'.ne',hu'.ne',den.ne',hs.ne',hm.ne']
  ring

theorem repeated_delay {u : ℝ≥0} (hu : 0<u) (hv : Integrable (fun x : ℝ≥0 => (x:ℝ)) V)
    (hm : 0<mean V) (h₂ : Integrable (fun x : ℝ≥0 => (x:ℝ)^2) V) {s : ℝ} (hs : 0<s) :
    Renewal.gapLST (extraDelay V 0 (vacationFraction V u)) s = (1-lst V s)/(s*mean V) ∧
    (∫ x, x ∂extraDelay V 0 (vacationFraction V u)) = second V/(2*mean V) := by
  have hp := mul_pos (show 0<(u:ℝ) from hu) hm
  rw [extra_transform V 0 _ hv hm hs,(standby_delay_mean V 0 _ hv hm h₂).2,fraction_coe V u hm]
  simp [hp.ne']

/-- Among vacations of fixed mean, the additional wait is minimized by
the deterministic vacation; equality identifies the duration almost surely. -/
theorem residual_minimum (hv : Integrable (fun x : ℝ≥0 => (x:ℝ)) V) (hm : 0<mean V)
    (h₂ : Integrable (fun x : ℝ≥0 => (x:ℝ)^2) V) :
    mean V/2 ≤ ∫ x, x ∂residual V ∧
    ((∫ x, x ∂residual V) = mean V/2 ↔ ∀ᵐ (v : ℝ≥0) ∂V, (v:ℝ)=mean V) := by
  have h := (memLp_two_iff_integrable_sq (by fun_prop)).mpr h₂
  have va := variance_eq_sub h
  change variance (fun b : ℝ≥0 => (b:ℝ)) V = second V-mean V^2 at va
  rw [(residual_service_mean V hv hm h₂).2]
  have den := mul_pos (by norm_num : (0:ℝ)<2) hm
  constructor
  · apply (le_div_iff₀ den).mpr
    nlinarith only [va,variance_nonneg (fun b : ℝ≥0 => (b:ℝ)) V]
  · have sc := variance_eq_integral h.aemeasurable
    have hs : MemLp (fun b : ℝ≥0 => (b:ℝ)-mean V) 2 V := h.sub (memLp_const _)
    have z := integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun b : ℝ≥0 => sq_nonneg ((b:ℝ)-mean V))
      ((memLp_two_iff_integrable_sq (by fun_prop)).mp hs)
    change variance (fun b : ℝ≥0 => (b:ℝ)) V = (∫ b : ℝ≥0, ((b:ℝ)-mean V)^2 ∂V) at sc
    constructor
    · intro e
      rw [div_eq_iff den.ne'] at e
      have vzero : (∫ b : ℝ≥0, ((b:ℝ)-mean V)^2 ∂V)=0 := by nlinarith only [e,va,sc]
      exact (z.mp vzero).mono fun b hb => by change ((b:ℝ)-mean V)^2 = 0 at hb; nlinarith only [hb]
    · intro e
      have vzero := z.mpr (e.mono fun b hb => by simp [hb])
      apply (div_eq_iff den.ne').mpr
      nlinarith only [va,sc,vzero]

/-- A longer constant vacation gives a shorter extra wait than the
equiprobable vacation of lengths one and seven (section 6.7.4). -/
theorem longer_with_shorter_wait :
    let V₁ := bernoulliMeasure (1:ℝ≥0) 7 (⟨1/2,by constructor <;> norm_num⟩ : unitInterval)
    let V₂ := Measure.dirac (5:ℝ≥0)
    mean V₁ = 4 ∧ mean V₂ = 5 ∧ (∫ x, x ∂residual V₁) = 25/8 ∧
      (∫ x, x ∂residual V₂) = 5/2 := by
  intro V₁ V₂
  have h₁ : mean V₁ = 4 := by norm_num [V₁,mean,integral_bernoulliMeasure]
  have h₂ : mean V₂ = 5 := by simp [V₂,mean]
  have i₁ := residual_service_mean V₁ (integrable_bernoulliMeasure ..) (h₁ ▸ by norm_num) (integrable_bernoulliMeasure ..)
  have i₂ := residual_service_mean V₂ (integrable_dirac (by simp)) (h₂ ▸ by norm_num) (integrable_dirac (by simp))
  rw [i₁.2,i₂.2,h₁,h₂]
  norm_num [V₁,V₂,second,integral_bernoulliMeasure]

end LeanQueueingTheory.Queue.VacationWorkload

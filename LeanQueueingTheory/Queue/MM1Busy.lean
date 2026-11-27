import LeanQueueingTheory.Queue.BusyClock

/-! # M/M/1 busy-period mean and variance (4.1.30–31) -/
namespace LeanQueueingTheory.MM1.Busy
open MeasureTheory ProbabilityTheory Set ContinuousTime ContinuousTime.PoissonArrival
open Probability Probability.Exponential

noncomputable abbrev system (r : Rates) := (clockLaw r).prod (inputs r)

theorem duration_lp (r : Rates) (i : ℕ) : MemLp (duration i) 2 (system r) := by
  apply (memLp_two_iff_integrable_sq (measurable_duration i).aestronglyMeasurable).mpr
  apply (integrable_prod_iff' ((measurable_duration i).pow_const 2).aestronglyMeasurable).mpr
  have sq (k) := (memLp_two_iff_integrable_sq (clock_lp r k).aestronglyMeasurable).mp (clock_lp r k)
  refine ⟨ae_of_all _ (fun w => sq (hit i w)),?_⟩
  have e (w : Innovation) : (∫ g, ‖duration i (g,w)^2‖ ∂clockLaw r) =
      ((hit i w:ℝ)^2+hit i w)/(r.speed:ℝ)^2 := by
    simp only [Real.norm_eq_abs,abs_sq,duration,clock_second]
  simp_rw [e]
  exact ((second_limit r i).1.add (by simpa only [pow_one] using (first_limit r i).1)).div_const _

theorem duration_mean (r : Rates) (i : ℕ) :
    ∫ z, duration i z ∂system r = first r i/(r.speed:ℝ) := by
  rw [integral_prod_symm _ ((duration_lp r i).integrable (by norm_num))]
  simp only [duration,clock_mean,integral_div]
  rw [←hit_mean]
  simp [raw]

theorem duration_second (r : Rates) (i : ℕ) :
    ∫ z, (duration i z)^2 ∂system r = (second r i+first r i)/(r.speed:ℝ)^2 := by
  have hi := (memLp_two_iff_integrable_sq (duration_lp r i).aestronglyMeasurable).mp (duration_lp r i)
  rw [integral_prod_symm _ hi]
  simp only [duration,clock_second,integral_div]
  have h1 : Integrable (fun w => (hit i w:ℝ)) (inputs r) := by simpa only [pow_one] using (first_limit r i).1
  rw [integral_add (second_limit r i).1 h1,←hit_second,←hit_mean]
  simp [raw]

/-- A single customer initiates a busy period in an otherwise empty system. -/
theorem busy_mean (r : Rates) : ∫ z, duration 1 z ∂system r = 1/(r.service-r.arrival) := by
  have drift_eq : (r.speed:ℝ)*drift r=r.service-r.arrival := by
    rw [drift,mul_sub]; exact congrArg₂ (·-·) r.scaled_death r.scaled_birth
  rw [duration_mean,first,Nat.cast_one,div_div, mul_comm,drift_eq]

theorem busy_variance (r : Rates) :
    variance (duration 1) (system r) = (r.service+r.arrival)/(r.service-r.arrival)^3 := by
  have hs : 0 < (r.speed:ℝ) := r.speed_pos
  have d : drift r=(r.service-r.arrival)/(r.speed:ℝ) := by
    apply (eq_div_iff hs.ne').mpr
    rw [mul_comm,drift,mul_sub]
    exact congrArg₂ (·-·) r.scaled_death r.scaled_birth
  have q : down r=r.service/(r.speed:ℝ) := (eq_div_iff hs.ne').mpr ((mul_comm ..).trans r.scaled_death)
  have p : up r=r.arrival/(r.speed:ℝ) := rfl
  rw [variance_eq_sub (duration_lp r 1)]
  change (∫ z, (duration 1 z)^2 ∂system r)-(∫ z, duration 1 z ∂system r)^2 = _
  rw [duration_second,busy_mean,second,first,d,q,p,Nat.cast_one]
  have speed : (r.speed:ℝ)=r.arrival+r.service := rfl
  rw [speed]
  have pos := sub_pos.mpr r.stable
  field_simp [(show r.arrival+r.service ≠ 0 from hs.ne'),pos.ne']
  ring

theorem busy_scv (r : Rates) :
    variance (duration 1) (system r)/(∫ z, duration 1 z ∂system r)^2 = (1+r.rho)/(1-r.rho) := by
  rw [busy_variance,busy_mean,Rates.rho]
  field_simp [r.service_pos.ne',(sub_pos.mpr r.stable).ne']

/-- One and the same Poisson proposal clock realizes these durations as
first empty times. This also covers zero external arrivals when the initial
customer is inserted at time zero. -/
theorem calendar_first_empty (r : Rates) (i : ℕ) :
    ∃ e : Gaps → Epochs,
      IsPoissonProcess (fun t w => (e w).count t) r.speed (clockLaw r) ∧
      ∀ᵐ z ∂system r, lengthAt ((e z.1).count (duration i z)) i z.2=0 ∧
        ∀ t : ℝ, 0 ≤ t → t < duration i z → 0 < lengthAt ((e z.1).count t) i z.2 := by
  obtain ⟨e,_,he,hp⟩ := canonical_process r.speed r.speed_pos
  refine ⟨e,hp,?_⟩
  have hh := (measurePreserving_fst (μ := clockLaw r) (ν := inputs r)).quasiMeasurePreserving.tendsto_ae.eventually he
  have hm := (measurePreserving_snd (μ := clockLaw r) (ν := inputs r)).quasiMeasurePreserving.tendsto_ae.eventually (eventually_empty r i)
  filter_upwards [hh,hm] with z hz hw
  have h0 : 0 < (e z.1).time 0 := ((e z.1).count_le 0 0).mp (by rw [show (e z.1).count 0 = 0 from hp.zero z.1])
  exact first_empty i e z.1 z.2 h0 hz hw

end LeanQueueingTheory.MM1.Busy

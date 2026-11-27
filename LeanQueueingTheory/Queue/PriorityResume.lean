import LeanQueueingTheory.Queue.PriorityTagged

/-! # Work seen by a tagged class and its preemptive-resume residence time -/
namespace LeanQueueingTheory.Queue.Priority
open MeasureTheory ProbabilityTheory ContinuousTime.StationaryLittle ContinuousTime.StationaryRecurrence
open scoped NNReal ENNReal
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
variable (P : Measure Ω) (S : Stream Ω)

/-- Select any observable of the prearrival state. At a fixed time, evolving
the last mark by the elapsed gap gives the very same law. -/
theorem seen_at_arrivals (Z : ℤ → Ω → A) (mZ : ∀ i,Measurable (Z i))
    [IsLocallyFiniteMeasure (PoissonSampling.events S Z P).fst]
    (stat : Stationary (PoissonSampling.events S Z P)) (L : Measure A) [IsProbabilityMeasure L]
    {r : ℝ} (hr : 0<r) (fresh : markIntensity (PoissonSampling.events S Z P)=ENNReal.ofReal r • L.prod (expMeasure r))
    (evolve : A × ℝ → ℝ≥0) (me : Measurable evolve) (before : A → ℝ≥0) (mb : Measurable before)
    (step : ∀ i,∀ᵐ w ∂P,evolve (Z i w,S.time (i+1) w-S.time i w)=before (Z (i+1) w))
    {snapshot : Ω → ℝ≥0∞} (observed : ∀ᵐ w ∂P,snapshot w=((PoissonSampling.atTime S Z evolve 0 w:ℝ≥0):ℝ≥0∞)) :
    HasLaw snapshot ((L.map before).map ((↑) : ℝ≥0 → ℝ≥0∞)) P := by
  have t:=PoissonSampling.calendar_law S Z mZ evolve me P stat L hr fresh 0
  rw [PoissonSampling.successor S Z mZ P stat evolve me before mb L hr fresh step] at t
  have e : HasLaw ((↑) : ℝ≥0 → ℝ≥0∞) ((L.map before).map ((↑) : ℝ≥0 → ℝ≥0∞)) (L.map before) :=
    ⟨by fun_prop,rfl⟩
  exact (e.comp t).congr observed

/-- In the projection onto a prefix of priority levels the work drains at
unit speed even while lower classes are present. These are observations at
successive prefix arrivals, recording the incoming work and the new size. -/
structure WorkPath (P : Measure Ω) (S : Stream Ω) (U B : Measure ℝ≥0) (r : ℝ) where
  marks : ℤ → Ω → ℝ≥0 × ℝ≥0
  meas : ∀ i,Measurable (marks i)
  locallyFinite : IsLocallyFiniteMeasure (PoissonSampling.events S marks P).fst
  stationary : Stationary (PoissonSampling.events S marks P)
  fresh : markIntensity (PoissonSampling.events S marks P)=ENNReal.ofReal r • (U.prod B).prod (expMeasure r)
  drain : ∀ i,∀ᵐ w ∂P,PoissonDrain.next (marks i w,S.time (i+1) w-S.time i w)=(marks (i+1) w).1

variable {P S}
theorem WorkPath.invariant {U B : Measure ℝ≥0} [IsProbabilityMeasure U] [IsProbabilityMeasure B] {r : ℝ}
    (D : WorkPath P S U B r) (hr : 0<r) : PoissonDrain.Invariant U B r := by
  let :=D.locallyFinite
  have m : Measurable PoissonDrain.next := by unfold PoissonDrain.next PoissonDrain.remaining; fun_prop
  have e:=PoissonSampling.successor S D.marks D.meas P D.stationary _ m Prod.fst measurable_fst (U.prod B) hr D.fresh D.drain
  have p : MeasurePreserving Prod.fst (U.prod B) U := measurePreserving_fst
  exact ⟨m.aemeasurable,e.trans p.map_eq⟩

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- The prefix contributes all work present before a tagged arrival. The
class-k customer's own service contributes once, while future strictly
higher-priority work can interrupt either interval. -/
theorem resume_times {U B D First Service : Measure ℝ≥0} [IsProbabilityMeasure U] [IsProbabilityMeasure B]
    {r h : ℝ} (path : WorkPath P S U B r) (hr : 0<r)
    (mean : Integrable (fun x : ℝ≥0 => (x:ℝ)) B) (sq : Integrable (fun x : ℝ≥0 => (x:ℝ)^2) B)
    (stable : r*moment B<1) (higher : h<1) (own : Integrable (fun x : ℝ≥0 => (x:ℝ)) D)
    (Q₁ Q₂ : Measure Ξ) (start : Tagged Q₁ U First h) (complete : Tagged Q₂ D Service h) :
    moment First=(r*secondMoment B/2)/((1-h)*(1-r*moment B)) ∧
    moment Service=moment D/(1-h) ∧
    moment First+moment Service=(r*secondMoment B/2)/((1-h)*(1-r*moment B))+moment D/(1-h) := by
  obtain ⟨integ,pk⟩:=PoissonDrain.workload_mean U B hr (path.invariant hr) mean sq stable
  have f:=(start.mean higher integ).2
  have s:=(complete.mean higher own).2
  change moment U=r*secondMoment B/(2*(1-r*moment B)) at pk
  rw [pk] at f
  have wait : moment First=(r*secondMoment B/2)/((1-h)*(1-r*moment B)) := by rw [f]; field_simp [(sub_pos.mpr higher).ne', (sub_pos.mpr stable).ne']
  exact ⟨wait,s,congrArg₂ (·+·) wait s⟩

/-- Pathwise decomposition of the elapsed residence at first entry into
service. The two portions may be dependent. -/
theorem sojourn_mean {First Service Total : Measure ℝ≥0} {Q : Measure Ξ} {wait finish : Ξ → ℝ≥0}
    (wf : HasLaw wait First Q) (sf : HasLaw finish Service Q)
    (total : HasLaw (fun w => wait w+finish w) Total Q)
    (hw : Integrable (fun x : ℝ≥0 => (x:ℝ)) First) (hs : Integrable (fun x : ℝ≥0 => (x:ℝ)) Service) :
    moment Total=moment First+moment Service := by
  have h₁:=wf.integral_comp (f := fun x : ℝ≥0 => (x:ℝ)) (by fun_prop)
  have h₂:=sf.integral_comp (f := fun x : ℝ≥0 => (x:ℝ)) (by fun_prop)
  have both:=total.integral_comp (f := fun x : ℝ≥0 => (x:ℝ)) (by fun_prop)
  rw [←wf.map_eq] at hw
  rw [←sf.map_eq] at hs
  have iw:=(integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ≥0 => (x:ℝ)) (Q.map wait)) wf.aemeasurable).mp hw
  have isv:=(integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ≥0 => (x:ℝ)) (Q.map finish)) sf.aemeasurable).mp hs
  simp only [Function.comp_apply] at both h₁ h₂
  simp only [NNReal.coe_add] at both
  change Integrable (fun w => (wait w:ℝ)) Q at iw
  change Integrable (fun w => (finish w:ℝ)) Q at isv
  rw [integral_add iw isv,h₁,h₂] at both
  exact both.symm

end LeanQueueingTheory.Queue.Priority

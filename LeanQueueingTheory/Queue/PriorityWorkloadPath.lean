import LeanQueueingTheory.Queue.PoissonSuccessor

/-! # Work-conserving nonpreemptive priorities on stationary sample paths -/
namespace LeanQueueingTheory.Queue.Priority.Records
open MeasureTheory ProbabilityTheory ContinuousTime.StationaryLittle ContinuousTime.StationaryRecurrence
open scoped NNReal ENNReal
variable {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (C : Records P ι) (S : Stream Ω)
  (Z : ℤ → Ω → ℝ≥0 × ℝ≥0) (mZ : ∀ i,Measurable (Z i))
  [IsLocallyFiniteMeasure (PoissonSampling.events S Z P).fst]
  (stat : Stationary (PoissonSampling.events S Z P))

include mZ stat in
/-- At each arrival, the first coordinate of the mark is the unfinished work
just before arrival, and the second is the independent size of the new job.
The queue drains the sum up to the next epoch, in any nonidling service order. -/
theorem conservation_on_paths (classes : Finset ι) (W B : Measure ℝ≥0) [IsProbabilityMeasure W] [IsProbabilityMeasure B]
    {r : ℝ≥0} (hr : 0<r) (mix : C.Mixture classes r B)
    (fresh : markIntensity (PoissonSampling.events S Z P)=ENNReal.ofReal r • (W.prod B).prod (expMeasure r))
    (drain : ∀ i,∀ᵐ w ∂P,PoissonDrain.next (Z i w,S.time (i+1) w-S.time i w)=(Z (i+1) w).1)
    (records_work : ∀ᵐ w ∂P,C.ahead classes classes w=((PoissonSampling.atTime S Z PoissonDrain.next 0 w:ℝ≥0):ℝ≥0∞))
    (hm : Integrable (fun x : ℝ≥0 => (x:ℝ)) B) (h2 : Integrable (fun x : ℝ≥0 => (x:ℝ)^2) B)
    (stable : (∑ i ∈ classes,C.intensity i)<1) (active : 0<(∑ i ∈ classes,C.intensity i)) :
    (∑ i ∈ classes,C.intensity i*moment (C.wait i))/(∑ i ∈ classes,C.intensity i)=
      C.residual classes/(1-∑ i ∈ classes,C.intensity i) := by
  have mf : Measurable PoissonDrain.next := by unfold PoissonDrain.next PoissonDrain.remaining; fun_prop
  have eq := PoissonSampling.successor S Z mZ P stat _ mf Prod.fst measurable_fst (W.prod B) (NNReal.coe_pos.mpr hr) fresh drain
  have proj : MeasurePreserving Prod.fst (W.prod B) W := measurePreserving_fst
  rw [proj.map_eq] at eq
  have atTime:=PoissonSampling.calendar_law S Z mZ _ mf P stat (W.prod B) (NNReal.coe_pos.mpr hr) fresh 0
  rw [eq] at atTime
  have embed : HasLaw ((↑) : ℝ≥0 → ℝ≥0∞) (W.map ((↑) : ℝ≥0 → ℝ≥0∞)) W := ⟨by fun_prop,rfl⟩
  exact C.conserved_wait classes W B r hr mix ((embed.comp atTime).congr records_work) ⟨mf.aemeasurable,eq⟩ hm h2 stable active

end LeanQueueingTheory.Queue.Priority.Records

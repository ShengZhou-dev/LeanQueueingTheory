import LeanQueueingTheory.Queue.PriorityResume

/-! # Nonpreemptive class mean waits from stationary queue observations -/
namespace LeanQueueingTheory.Queue.Priority
open MeasureTheory ProbabilityTheory ContinuousTime.StationaryLittle ContinuousTime.StationaryRecurrence
open scoped NNReal ENNReal
variable {Ω A Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Ξ]

/-- Data read from the same stationary queue at all arrival epochs and at
the tagged class epochs. The arrival state contains the record of unfinished
customers, from which the eligible work of each prefix is read. -/
structure StrictSystem (P : Measure Ω) (C : Records P ℕ) (N : ℕ) (A Ξ : Type*)
    [MeasurableSpace A] [MeasurableSpace Ξ] where
  stream : Stream Ω
  Z : ℤ → Ω → A
  measurable_marks : ∀ i,Measurable (Z i)
  locallyFinite : IsLocallyFiniteMeasure (PoissonSampling.events stream Z P).fst
  stationary : Stationary (PoissonSampling.events stream Z P)
  L : Measure A
  probability : IsProbabilityMeasure L
  r : ℝ
  positive : 0<r
  fresh : markIntensity (PoissonSampling.events stream Z P)=ENNReal.ofReal r • L.prod (expMeasure r)
  before : ℕ → A → ℝ≥0
  mb : ∀ k,Measurable (before k)
  evolve : ℕ → A × ℝ → ℝ≥0
  me : ∀ k,Measurable (evolve k)
  step : ∀ k≤N,∀ i,∀ᵐ w ∂P,evolve k (Z i w,stream.time (i+1) w-stream.time i w)=before k (Z (i+1) w)
  snapshot : ∀ k≤N,∀ᵐ w ∂P,C.ahead (Finset.range N) (Finset.range k) w=
    ((PoissonSampling.atTime stream Z (evolve k) 0 w:ℝ≥0):ℝ≥0∞)
  B : Measure ℝ≥0
  service_probability : IsProbabilityMeasure B
  total : WorkPath P stream (L.map (before N)) B r
  mean : Integrable (fun x : ℝ≥0 => (x:ℝ)) B
  square : Integrable (fun x : ℝ≥0 => (x:ℝ)^2) B
  mix : r*moment B=load C.intensity N
  tagLaw : ℕ → Measure Ξ
  tagged : ∀ k<N,Tagged (tagLaw k) (L.map (before (k+1))) (C.wait k) (load C.intensity k)

namespace StrictSystem
variable {P : Measure Ω} {C : Records P ℕ} {N : ℕ} (Q : StrictSystem P C N A Ξ)

include Q
theorem class_mean (stable : load C.intensity N<1) (k : ℕ) (hk : k<N) :
    moment (C.wait k)=C.residual (Finset.range N)/((1-load C.intensity k)*(1-load C.intensity (k+1))) := by
  let :=Q.probability
  let :=Q.service_probability
  let :=Q.locallyFinite
  let : IsProbabilityMeasure (Q.L.map (Q.before N)):=Measure.isProbabilityMeasure_map (Q.mb N).aemeasurable
  have seen (j : ℕ) (hj : j≤N) := seen_at_arrivals P Q.stream Q.Z Q.measurable_marks Q.stationary Q.L Q.positive
    Q.fresh (Q.evolve j) (Q.me j) (Q.before j) (Q.mb j) (Q.step j hj) (Q.snapshot j hj)
  have int:=(PoissonDrain.workload_mean _ Q.B Q.positive (Q.total.invariant Q.positive) Q.mean Q.square (Q.mix ▸ stable)).1
  have sub (j : ℕ) (hj : j≤N) : load C.intensity j<1 := by
    apply lt_of_le_of_lt _ stable
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
    intro i _ _
    exact mul_nonneg (C.rate i).coe_nonneg (integral_nonneg fun x => x.coe_nonneg)
  exact C.strict_wait (fun i => Q.L.map (Q.before (i+1))) Q.tagLaw (fun i hi => seen (i+1) hi)
    (fun i hi => C.eligible_integrable hi (seen (i+1) hi) (seen N le_rfl) int) Q.tagged sub k hk

end StrictSystem
end LeanQueueingTheory.Queue.Priority

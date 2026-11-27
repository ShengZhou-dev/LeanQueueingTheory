import LeanQueueingTheory.Queue.PhaseQueueStability
import LeanQueueingTheory.Markov.BlockClockQuadratic
import LeanQueueingTheory.Markov.BlockClockSampling
import LeanQueueingTheory.Queue.PhaseMultiCalendar
import LeanQueueingTheory.Queue.PhaseMultiBlocking
import LeanQueueingTheory.Queue.PhaseVirtualWait

/-! # Calendar solution and boundary rows for PH/PH/1 and PH/M/s(k) -/
namespace LeanQueueingTheory.Queue.PhaseQueue
open Markov Markov.PhaseType Markov.QuasiBirthDeath PhaseClock Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
variable {I H : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype H] [DecidableEq H] [Nonempty H]
  [MeasurableSpace (StripState I (I×H))] [MeasurableSingletonClass (StripState I (I×H))]
  (A : Representation I) (S : Representation H)

theorem calendar_law (load : frequency A<frequency S) (conn : (blocks A S).events.Communicates) :
    let B:=blocks A S
    let R:=B.rateMatrix
    let U:=BlockClock.intensityMatrix B.up
    let D:=BlockClock.intensityMatrix B.down
    ∃ μ : Measure (StripState I (I×H)), ∃ _hm : IsProbabilityMeasure μ,
      (∀ t,(Uniformization.transition B.events.kernel B.speed t).Invariant μ) ∧
      (∀ n,Green.real (Green.Blocks.layer μ.toPMF n)=Green.real (Green.Blocks.layer μ.toPMF 0)*R^n) ∧
      (Green.Blocks.lowRow μ.toPMF=Green.Blocks.lowRow μ.toPMF*B.blocks.low+Green.Blocks.layer μ.toPMF 0*B.blocks.leave) ∧
      (Green.Blocks.layer μ.toPMF 0=Green.Blocks.lowRow μ.toPMF*B.blocks.enter+Green.Blocks.layer μ.toPMF 0*B.blocks.stay+
        Green.Blocks.layer μ.toPMF 1*B.blocks.down) ∧
      ((∑ j : I,μ.real {.inl j})+(∑ j : I×H,(Green.real (Green.Blocks.layer μ.toPMF 0)*(1-R)⁻¹) () j)=1) ∧
      R^2*D+R*B.holding+U=0 ∧ (∀ X,Green.Positive X → X^2*D+X*B.holding+U=0 → ∀ i j,R i j≤X i j) := by
  let B:=blocks A S
  obtain ⟨μ,hm,inv⟩:=stationary A S load
  let :=hm
  let o:=Classical.arbitrary I
  obtain ⟨rows,low,first,norm⟩:=B.calendar μ inv o conn
  exact ⟨μ,hm,inv,rows,low,first,norm,B.least_generator (B.finite_rate μ inv o conn)⟩

end LeanQueueingTheory.Queue.PhaseQueue

namespace LeanQueueingTheory.Queue.PhaseMulti
open Markov Markov.PhaseType PhaseClock MeasureTheory ProbabilityTheory Set StatisticalMultiplexer
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  (T : Representation I) (s k : ℕ) (r : ℝ≥0)

theorem finite_queue : let N:=s+k
    let d:=departures s r
    let C:=finitePopulation T N ((s:ℝ≥0)*r) d (by simp [d,departures]) (departures_le s r)
    let w:=finiteWeight T N d
    let Z:=∑ n ∈ Finset.range (N+1),∑ i,w n i
    ∃ π : Measure (ℕ×I),IsProbabilityMeasure π ∧
      (∀ t,(Uniformization.transition C.clock.kernel C.speed t).Invariant π) ∧
      (∀ n i,π.real {(n,i)}=Z⁻¹*w n i) ∧
      (cond (π.prod volume) (offers (fun x => exit T x.2) univ)).real (Prod.fst ⁻¹' {x : ℕ×I | x.1=N})=
        Z⁻¹/frequency T := by
  let N:=s+k
  let d:=departures s r
  have empty : d 0=0:=by simp [d,departures]
  let C:=finitePopulation T N ((s:ℝ≥0)*r) d empty (departures_le s r)
  obtain ⟨π,hm,inv,e⟩:=finite_calendar T N ((s:ℝ≥0)*r) d empty (departures_le s r)
  let :=hm
  exact ⟨π,hm,inv,e,blocking T N _ d empty (departures_le s r) π
    ((Uniformization.invariant_iff _ C.positive π).mp inv) _ (e N)⟩

end LeanQueueingTheory.Queue.PhaseMulti

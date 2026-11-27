import LeanQueueingTheory.Markov.PhaseObservation
import LeanQueueingTheory.Markov.RandomPeriodPath

/-! # The observed queue state at the end of a PH period -/
namespace LeanQueueingTheory.Markov.PhaseObservation
open Matrix MeasureTheory ProbabilityTheory Set PhaseType ContinuousTime
open scoped NNReal
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable (C : ConservativeGenerator I) (S : Representation J)

/-- Jointly sample a service lifetime, a Poisson proposal clock and the
independent state-transition maps. Observe the chain at that very lifetime. -/
theorem path_terminal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → Epochs) (he : ∀ n, Measurable (fun ω => (e ω).time n))
    (hN : IsPoissonProcess (fun t ω => (e ω).count t) C.rate P) (i j : I) :
    (S.lifetime.prod (P.prod (RandomMapChain.law C.kernel))).real
      {z | RandomMapChain.state ((e z.2.1).count z.1) i z.2.2 = j} = terminal C S i j := by
  exact (C.independent_observation S.lifetime S.lifetime_supported P e he hN i j).trans (sampled_matrix C S i j)

end LeanQueueingTheory.Markov.PhaseObservation

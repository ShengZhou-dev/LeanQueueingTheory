import LeanQueueingTheory.Markov.LabeledProposals
import LeanQueueingTheory.Markov.BernoulliFlux

/-! # Poisson output from a stationary stream of labeled proposals

A single label has Poisson output if its incoming flux to each state is a
constant times that state's stationary probability. No time reversibility
of the full network is assumed.
-/
namespace LeanQueueingTheory.Markov.BoundedEvents
open MeasureTheory ProbabilityTheory Set ContinuousTime LeanQueueingTheory.Probability
open scoped ENNReal NNReal
variable {E L : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace E] [Countable E]
    [MeasurableSingletonClass E] [DecidableEq E] (J : BoundedEvents E L)

def flag (l : L) (z : E × Draw E L) := decide (selected z = some l)

omit [Fintype L] [DecidableEq E] in
@[fun_prop] theorem measurable_flag (l : L) : Measurable (flag (E := E) l) :=
  (Measurable.of_discrete (f := fun m : Option L => decide (m=some l))).comp measurable_selected

theorem flag_joint (π : Measure E) [IsProbabilityMeasure π] (hπ : J.kernel.Invariant π)
    (l : L) (p : unitInterval)
    (flux : ∀ j, J.incoming π j l = π {j} * ((unitInterval.toNNReal p * J.speed : ℝ≥0):ℝ≥0∞)) :
    HasLaw (fun z => (flag l z,J.next z)) ((bernoulliMeasure true false p).prod π) (π.prod J.drawLaw) := by
  apply MarkedOutput.joint_of_flux _ π _ _ (measurable_flag l) J.measurable_next (J.next_law π hπ) p
  intro j
  have he : {z : E × Draw E L | flag l z=true ∧ J.next z=j}={z | selected z=some l ∧ J.next z=j} := by
    ext z; simp [flag]
  rw [he]
  apply (ENNReal.mul_left_inj (ENNReal.coe_ne_zero.mpr J.positive.ne') ENNReal.coe_ne_top).mp
  rw [J.output_flux,flux,ENNReal.coe_mul]; ac_rfl

theorem output_process {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : CountPath Ω) (hN : IsPoissonProcess N J.speed P) (π : Measure E) [IsProbabilityMeasure π]
    (hπ : J.kernel.Invariant π) (l : L) (p : unitInterval)
    (flux : ∀ j, J.incoming π j l = π {j} * ((unitInterval.toNNReal p * J.speed : ℝ≥0):ℝ≥0∞)) :
    IsPoissonProcess (fun t (z : Ω × (E × (ℕ → Draw E L))) =>
      BernoulliBlocks.tally (N t z.1) (MarkedOutput.marks (flag l) J.next z.2))
      (Poisson.keptRate J.speed p) (P.prod (π.prod (Measure.infinitePi (fun _ : ℕ => J.drawLaw)))) := by
  have h := MarkedOutput.iid (flag l) J.next (measurable_flag l) J.measurable_next π J.drawLaw _
    (J.flag_joint π hπ l p flux)
  have mp := h.measurePreserving (MarkedOutput.measurable_marks _ _ (measurable_flag l) J.measurable_next)
  exact ((MarkedPoisson.processes N p hN).1.pullback ((MeasurePreserving.id P).prod mp))

end LeanQueueingTheory.Markov.BoundedEvents

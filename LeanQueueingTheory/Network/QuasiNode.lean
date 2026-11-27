import LeanQueueingTheory.Markov.RandomCut
import LeanQueueingTheory.Markov.BernoulliFlux
import LeanQueueingTheory.ContinuousTime.PoissonMarks

/-! # Quasi-reversibility of a countable stationary Markov node with labeled events

The arrival mark is drawn from a fresh innovation. For departures one checks the
flux into each post-event state. Both streams and the observed state are built
on the same clock and the same sequence of proposals.
-/
namespace LeanQueueingTheory.Network
open MeasureTheory ProbabilityTheory Set ContinuousTime Markov Probability
open Probability.IidSequence Probability.BernoulliBlocks
open scoped NNReal ENNReal

structure QuasiNode (E M : Type*) [MeasurableSpace E] [MeasurableSpace M] where
  step : E × M → E
  input : M → Bool
  output : E × M → Bool
  step_meas : Measurable step
  input_meas : Measurable input
  output_meas : Measurable output

namespace QuasiNode
variable {E M Ω : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  [MeasurableSpace M] [MeasurableSpace Ω] (J : QuasiNode E M)

abbrev Sample (Ω E M : Type*) := Ω × (E × (ℕ → M))
noncomputable abbrev law (P : Measure Ω) (π : Measure E) (μ : Measure M) :=
  P.prod (π.prod (Measure.infinitePi (fun _ : ℕ => μ)))

def population (N : CountPath Ω) (t : ℝ≥0) (z : Sample Ω E M) := ((MarkedOutput.restart J.step)^[N t z.1] z.2).1
def arrivals (N : CountPath Ω) (t : ℝ≥0) (z : Sample Ω E M) := tally (N t z.1) (J.input ∘ z.2.2)
def departures (N : CountPath Ω) (t : ℝ≥0) (z : Sample Ω E M) := tally (N t z.1) (MarkedOutput.marks J.output J.step z.2)

variable {P : Measure Ω} [IsProbabilityMeasure P] (N : CountPath Ω) {speed : ℝ≥0} (clock : IsPoissonProcess N speed P)
    (π : Measure E) [IsProbabilityMeasure π] (μ : Measure M) [IsProbabilityMeasure μ]

include clock

omit [Countable E] [MeasurableSingletonClass E] in
theorem poisson_input (p : unitInterval) (input : HasLaw J.input (bernoulliMeasure true false p) μ) :
    IsPoissonProcess (J.arrivals N) (Poisson.keptRate speed p) (law P π μ) := by
  let Q := Measure.infinitePi (fun _ : ℕ => μ)
  have path : MeasurePreserving (fun w : ℕ → M => J.input ∘ w) Q (BernoulliBlocks.law p) := by
    refine ⟨measurable_pi_iff.mpr (fun i => J.input_meas.comp (measurable_pi_apply i)),?_⟩
    change (Measure.infinitePi _).map (fun w i => J.input (w i))=_
    rw [Measure.infinitePi_map_pi (fun _ : ℕ => μ) (fun _ => J.input_meas),input.map_eq]
  exact ((MarkedPoisson.processes N p clock).1.pullback ((MeasurePreserving.id P).prod (path.comp measurePreserving_snd)))

/-- Classwise incoming departure flux divided by the proposal clock speed. -/
def Flux (π : Measure E) (μ : Measure M) (q : unitInterval) :=
  ∀ j,(π.prod μ) {z | J.output z=true ∧ J.step z=j}=(unitInterval.toNNReal q:ℝ≥0∞)*π {j}

variable (q : unitInterval) (stat : HasLaw J.step π (π.prod μ)) (flux : J.Flux π μ q)
include stat flux

theorem poisson_output : IsPoissonProcess (J.departures N) (Poisson.keptRate speed q) (law P π μ) := by
  have one := MarkedOutput.joint_of_flux _ π J.output J.step J.output_meas J.step_meas stat q flux
  have h := MarkedOutput.iid J.output J.step J.output_meas J.step_meas π μ _ one
  exact ((MarkedPoisson.processes N q clock).1.pullback ((MeasurePreserving.id P).prod
    (h.measurePreserving (MarkedOutput.measurable_marks _ _ J.output_meas J.step_meas))))

omit clock stat flux [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] [MeasurableSpace M] in
private theorem remaining (step : E × M → E) (n : ℕ) (z : E × (ℕ → M)) : ((MarkedOutput.restart step)^[n] z).2=suffix n z.2 := by
  induction n generalizing z with
  | zero => funext j; change z.2 j=z.2 (0+j); simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih]; funext j; change z.2 (1+(n+j))=z.2 (n+1+j); exact congrArg z.2 (by omega)

/-- At a deterministic time the state is jointly independent of all later arrivals
and the entire departure history since the stationary process was started. -/
theorem independent_histories (T : ℝ≥0) : IndepFun (J.population N T)
    (fun z => (fun u : ℝ≥0 => J.arrivals N (T+u) z-J.arrivals N T z,
      fun t : Iic T => J.departures N t z)) (law P π μ) := by
  let lift (n : ℕ) (v : Fin n → Bool) (i : ℕ) := if h : i<n then v ⟨i,h⟩ else false
  let obs (n : ℕ) (z : Ω × ((Fin n → Bool) × (ℕ → M))) :=
    ((fun u : ℝ≥0 => tally (N (T+u) z.1-n) (J.input ∘ z.2.2)),
      (fun t : Iic T => tally (N t z.1) (lift n z.2.1)))
  have tm : Measurable (fun v : ℕ × (ℕ → Bool) => tally v.1 v.2) := measurable_from_prod_countable_right measurable_tally
  have hm (n : ℕ) : Measurable (obs n) := by
    apply Measurable.prodMk <;> apply measurable_pi_iff.mpr
    · intro u; exact tm.comp (((clock.measurable _).comp measurable_fst |>.sub measurable_const).prodMk
        (measurable_pi_iff.mpr (fun i => J.input_meas.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))))
    · intro t; exact tm.comp (((clock.measurable _).comp measurable_fst).prodMk
        ((Measurable.of_discrete (f := lift n)).comp (measurable_fst.comp measurable_snd)))
  have one := MarkedOutput.joint_of_flux _ π J.output J.step J.output_meas J.step_meas stat q flux
  have hh := MarkedOutput.independent_clock_history J.output J.step J.output_meas J.step_meas π μ _ one
    P (N T) (clock.measurable _) obs hm
  apply hh.congr .rfl; apply Filter.Eventually.of_forall; intro z
  apply Prod.ext
  · funext u
    change tally (N (T+u) z.1-N T z.1) (J.input ∘ ((MarkedOutput.restart J.step)^[N T z.1] z.2).2) = _
    rw [remaining]; unfold arrivals
    have h := clock.monotone z.1 (show T≤T+u from le_add_right le_rfl)
    have e := tally_add (N T z.1) (N (T+u) z.1-N T z.1) (J.input ∘ z.2.2)
    rw [Nat.add_sub_of_le h] at e
    change tally _ (suffix (N T z.1) (J.input ∘ z.2.2))=tally (N (T+u) z.1) (J.input ∘ z.2.2)-tally (N T z.1) (J.input ∘ z.2.2)
    exact (Nat.add_sub_cancel_left _ _).symm.trans (congrArg (fun v => v-tally (N T z.1) (J.input ∘ z.2.2)) e.symm)
  · funext t
    change tally (N t z.1) (lift (N T z.1) (fun i => MarkedOutput.marks J.output J.step z.2 i.val))=_
    unfold tally departures; apply Finset.sum_congr rfl; intro i hi
    simp [lift,(Finset.mem_range.mp hi).trans_le (clock.monotone z.1 t.property)]

end QuasiNode
end LeanQueueingTheory.Network

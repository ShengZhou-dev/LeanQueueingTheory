import LeanQueueingTheory.Markov.BoundedEvents
import LeanQueueingTheory.Markov.MarkedOutput
import LeanQueueingTheory.ContinuousTime.PoissonMarks

/-! # Sampling the actual event of a uniformized chain

Each proposal has one independent random label for every possible current
state. Only the current state's coordinate is consumed. This exposes exits
and self-routes which cannot be inferred by looking at population changes.
-/
namespace LeanQueueingTheory.Markov.BoundedEvents
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
variable {E L : Type*} [Fintype L] [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]

scoped instance labelMeasurableSpace : MeasurableSpace (Option L) := ⊤
scoped instance labelDiscrete : DiscreteMeasurableSpace (Option L) := ⟨fun _ => trivial⟩

variable (J : BoundedEvents E L)
abbrev Draw (E L : Type*) := E → Option L
noncomputable abbrev drawLaw := Measure.infinitePi (fun i => (J.labels i).toMeasure)

def selected (z : E × Draw E L) := z.2 z.1
def next (z : E × Draw E L) := J.target z.1 (selected z)

omit [Fintype L] in
@[fun_prop] theorem measurable_selected : Measurable (selected (E := E) (L := L)) :=
  measurable_from_prod_countable_right (fun i => measurable_pi_apply i)

@[fun_prop] theorem measurable_next : Measurable J.next :=
  measurable_from_prod_countable_right (fun i => (Measurable.of_discrete (f := J.target i)).comp (measurable_pi_apply i))

theorem next_row (i : E) : HasLaw (fun m : Draw E L => J.next (i,m)) (J.kernel i) J.drawLaw := by
  have he := (measurePreserving_eval_infinitePi (fun k => (J.labels k).toMeasure) i).hasLaw
  have ht : HasLaw (J.target i) (J.kernel i) (J.labels i).toMeasure :=
    ⟨Measurable.of_discrete.aemeasurable,PMF.toMeasure_map _ _ Measurable.of_discrete⟩
  exact ht.comp he

theorem next_law (π : Measure E) [IsProbabilityMeasure π] (hπ : J.kernel.Invariant π) :
    HasLaw J.next π (π.prod J.drawLaw) := by
  refine ⟨J.measurable_next.aemeasurable,Measure.ext (fun A hA => ?_)⟩
  rw [Measure.map_apply J.measurable_next hA,Measure.prod_apply (J.measurable_next hA)]
  have eq (i : E) : J.drawLaw (Prod.mk i ⁻¹' (J.next ⁻¹' A)) = J.kernel i A := (J.next_row i).measure_eq hA
  simp_rw [eq]
  rw [← Measure.bind_apply hA J.kernel.aemeasurable]
  exact congrArg (fun m : Measure E => m A) hπ

def proposal (n : ℕ) (z : E × (ℕ → Draw E L)) :=
  (MarkedChain.after (fun i m => J.next (i,m)) n z.1 z.2,z.2 n)

theorem proposal_law (π : Measure E) [IsProbabilityMeasure π] (hπ : J.kernel.Invariant π) (n : ℕ) :
    HasLaw (J.proposal n) (π.prod J.drawLaw) (π.prod (Measure.infinitePi (fun _ : ℕ => J.drawLaw))) := by
  let f := fun (i : E) (m : Draw E L) => J.next (i,m)
  have hm (i : E) : Measurable (f i) := J.measurable_next.comp (measurable_const.prodMk measurable_id)
  have h := MarkedChain.stationary_tail f hm J.drawLaw J.kernel J.next_row π hπ n
  have head := (MeasurePreserving.id π).prod (measurePreserving_eval_infinitePi (fun _ : ℕ => J.drawLaw) 0)
  change HasLaw (fun z : E × (ℕ → Draw E L) => (MarkedChain.after f n z.1 z.2,z.2 n)) _ _
  simpa only [LeanQueueingTheory.Probability.IidSequence.suffix,Nat.add_zero,Function.comp_def,
    Prod.map_apply,id_eq,f] using head.hasLaw.comp h

@[fun_prop] theorem measurable_proposal (n : ℕ) : Measurable (J.proposal n) := by
  let f := fun (i : E) (m : Draw E L) => J.next (i,m)
  have hm (i : E) : Measurable (f i) := J.measurable_next.comp (measurable_const.prodMk measurable_id)
  exact (measurable_from_prod_countable_right (MarkedChain.measurable_after_of_countable_states f hm n)).prodMk
    ((measurable_pi_apply n).comp measurable_snd)

theorem proposal_conditioned (π : Measure E) [IsProbabilityMeasure π] (hπ : J.kernel.Invariant π)
    (n : ℕ) {A : Set (E × Draw E L)} (hA : MeasurableSet A) :
    let P := π.prod (Measure.infinitePi (fun _ : ℕ => J.drawLaw))
    HasLaw (J.proposal n) (ProbabilityTheory.cond (π.prod J.drawLaw) A)
      (ProbabilityTheory.cond P (J.proposal n ⁻¹' A)) := by
  intro P
  have h := J.proposal_law π hπ n
  have hm := J.measurable_proposal n
  refine ⟨hm.aemeasurable,?_⟩
  have mass : P (J.proposal n ⁻¹' A) = (π.prod J.drawLaw) A := h.measure_eq hA
  simp only [ProbabilityTheory.cond,Measure.map_smul,mass,← Measure.restrict_map hm hA,show P.map (J.proposal n) = π.prod J.drawLaw from h.map_eq]

variable [DecidableEq E]

theorem recorded_flux (π : Measure E) [IsProbabilityMeasure π] (l : L) (g : E → E) (j : E) :
    (π.prod J.drawLaw) {z | selected z = some l ∧ g z.1 = j} * (J.speed:ℝ≥0∞) =
      ∑' i, if g i = j then π {i} * (J.rate i l:ℝ≥0∞) else 0 := by
  let A := {z : E × Draw E L | selected z = some l ∧ g z.1 = j}
  have hA : MeasurableSet A := (measurable_selected (measurableSet_singleton _)).inter
    (((Measurable.of_discrete (f := g)).comp measurable_fst) (measurableSet_singleton _))
  have sectionMass (i : E) : J.drawLaw (Prod.mk i ⁻¹' A) =
      if g i = j then (J.labels i) (some l) else 0 := by
    by_cases h : g i=j
    · rw [if_pos h]
      have eq : Prod.mk i ⁻¹' A = (fun m : Draw E L => m i) ⁻¹' {some l} := by ext m; simp [A,h,selected]
      rw [eq,(measurePreserving_eval_infinitePi (fun k => (J.labels k).toMeasure) i).measure_preimage
        (measurableSet_singleton _).nullMeasurableSet,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    · have eq : Prod.mk i ⁻¹' A = ∅ := by ext m; simp [A,h]
      simp [eq,h]
  change (π.prod J.drawLaw) A * _ = _
  rw [Measure.prod_apply hA,lintegral_countable',← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro i
  rw [sectionMass]
  by_cases h : g i=j
  · rw [if_pos h,if_pos h,mul_comm _ (π {i}),mul_assoc]
    congr 1
    change ((J.rate i l/J.speed:ℝ≥0):ℝ≥0∞) * (J.speed:ℝ≥0∞) = _
    rw [← ENNReal.coe_mul,div_mul_cancel₀ _ J.positive.ne']
  · simp [h]

/-- At a step with a specified label the observed next state is precisely
the destination of that label, also for an unobservable self-transition. -/
theorem output_flux (π : Measure E) [IsProbabilityMeasure π] (l : L) (j : E) :
    (π.prod J.drawLaw) {z | selected z = some l ∧ J.next z = j} * (J.speed:ℝ≥0∞) =
      J.incoming π j l := by
  have he : {z : E × Draw E L | selected z = some l ∧ J.next z = j} =
      {z | selected z = some l ∧ J.move z.1 l = j} := by
    ext z
    by_cases h : selected z = some l <;> simp [h,next,target]
  rw [he]
  exact J.recorded_flux π l (fun i => J.move i l) j

end LeanQueueingTheory.Markov.BoundedEvents

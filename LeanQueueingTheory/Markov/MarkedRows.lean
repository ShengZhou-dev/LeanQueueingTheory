import LeanQueueingTheory.Network.QuasiNode
import LeanQueueingTheory.Network.NodeTransfer
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Realizing labeled transition probabilities with an external input flag

The input flag is drawn before the transition. Conditioning a row on that flag
preserves the joint distribution of the physical event label and the next state.
-/
namespace LeanQueueingTheory.Markov.MarkedRows
open MeasureTheory ProbabilityTheory Set Network NodeTransfer
open scoped ENNReal NNReal
variable {E L : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  [MeasurableSpace L] [Countable L] [MeasurableSingletonClass L] [Nonempty L]

noncomputable abbrev Flags (p : unitInterval) := bernoulliMeasure true false p

structure Model (E L : Type*) where
  prob : L → Rates E
  input : L → Bool
  output : L → Bool
  p : unitInterval
  row : ∀ x a,(∑' z : L × E,if input z.1=a then prob z.1 x z.2 else 0)=Flags p {a}

namespace Model
variable (D : Model E L)
noncomputable def slice (x : E) (a : Bool) (z : L × E) :=
  if D.input z.1=a then D.prob z.1 x z.2 else 0

noncomputable def conditional (x : E) (a : Bool) : PMF (L × E) :=
  if h : Flags D.p {a}=0 then PMF.pure (Classical.choice ‹Nonempty L›,x)
  else PMF.normalize (D.slice x a) (by rw [show ∑' z,D.slice x a z=Flags D.p {a} from D.row x a]; exact h)
    (by rw [show ∑' z,D.slice x a z=Flags D.p {a} from D.row x a]; exact measure_ne_top (Flags D.p) {a})

omit [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] [MeasurableSpace L] [Countable L] [MeasurableSingletonClass L] in
theorem reconstruct (x : E) (a : Bool) (z : L × E) :
    Flags D.p {a} * D.conditional x a z=D.slice x a z := by
  by_cases h : Flags D.p {a}=0
  · have zero : ∑' z,D.slice x a z=0 := (D.row x a).trans h
    simp [h,ENNReal.tsum_eq_zero.mp zero z]
  · rw [conditional,dif_neg h,PMF.normalize_apply,show ∑' z,D.slice x a z=Flags D.p {a} from D.row x a,
      mul_left_comm,ENNReal.mul_inv_cancel h (measure_ne_top (Flags D.p) {a}),mul_one]

abbrev Noise (E L : Type*) := Bool × (Bool × E → L × E)
noncomputable abbrev noiseLaw := (Flags D.p).prod (Measure.infinitePi
  (fun i : Bool × E => (D.conditional i.2 i.1).toMeasure))

def pick (x : E) (m : Noise E L) := m.2 (m.1,x)

omit [Countable E] [MeasurableSingletonClass E] [Countable L] [MeasurableSingletonClass L] [Nonempty L] in
@[fun_prop] theorem measurable_pick (x : E) : Measurable (pick (L := L) x) :=
  measurable_from_prod_countable_right (fun b => measurable_pi_apply (b,x))

omit [Countable E] [Countable L] in
theorem row_atom (x : E) (a : Bool) (z : L × E) :
    D.noiseLaw {m | m.1=a ∧ pick x m=z}=D.slice x a z := by
  have eq : {m : Noise E L | m.1=a ∧ pick x m=z}=
      {a} ×ˢ ((fun f : Bool × E → L × E => f (a,x)) ⁻¹' {z}) := by
    ext m; constructor
    · rintro ⟨h,k⟩; exact ⟨h,by simpa [pick,h] using k⟩
    · rintro ⟨h,k⟩; change m.1=a at h; exact ⟨h,by simpa [pick,h] using k⟩
  rw [eq,Measure.prod_prod,(measurePreserving_eval_infinitePi _ (a,x)).measure_preimage (measurableSet_singleton z).nullMeasurableSet,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),reconstruct]

omit [Countable E] [Countable L] in
theorem picked_atom (x : E) (z : L × E) : D.noiseLaw (pick x ⁻¹' {z})=D.prob z.1 x z.2 := by
  have e : pick x ⁻¹' {z}={m : Noise E L | m.1=false ∧ pick x m=z}∪{m | m.1=true ∧ pick x m=z} := by
    ext m; cases h : m.1 <;> simp [h]
  have hd : Disjoint {m : Noise E L | m.1=false ∧ pick x m=z} {m | m.1=true ∧ pick x m=z} :=
    Set.disjoint_left.mpr (fun _ h k => Bool.noConfusion (h.1.symm.trans k.1))
  rw [e,measure_union hd ((measurable_fst (measurableSet_singleton _)).inter (measurable_pick x (measurableSet_singleton z))),D.row_atom,D.row_atom]
  cases h : D.input z.1 <;> simp [slice,h]

omit [Countable L] [MeasurableSingletonClass L] [Nonempty L] in
@[fun_prop] theorem measurable_event : Measurable (fun z : E × Noise E L => pick z.1 z.2) :=
  measurable_from_prod_countable_right measurable_pick

def node : QuasiNode E (Noise E L) where
  step z := (pick z.1 z.2).2
  input := Prod.fst
  output z := D.output (pick z.1 z.2).1
  step_meas := measurable_snd.comp measurable_event
  input_meas := measurable_fst
  output_meas := (Measurable.of_discrete (f := D.output)).comp (measurable_fst.comp measurable_event)

theorem input_law : HasLaw D.node.input (Flags D.p) D.noiseLaw := measurePreserving_fst.hasLaw

omit [Countable L] in
/-- Joint probability of a physical label and the post-event state in stationarity. -/
theorem edge (π : Measure E) [IsProbabilityMeasure π] (l : L) (y : E) :
    (π.prod D.noiseLaw) {z | pick z.1 z.2=(l,y)}=push (fun x => π {x}) (D.prob l) y := by
  change (π.prod D.noiseLaw) ((fun z => pick z.1 z.2) ⁻¹' {(l,y)})=_
  rw [Measure.prod_apply (measurable_event (measurableSet_singleton (l,y))),lintegral_countable']
  apply tsum_congr; intro x
  change D.noiseLaw (pick x ⁻¹' {(l,y)})*π {x}=_
  rw [D.picked_atom,mul_comm]

theorem selected_flux (π : Measure E) [IsProbabilityMeasure π] (f : L → Bool) (y : E) :
    (π.prod D.noiseLaw) {z | f (pick z.1 z.2).1=true ∧ (pick z.1 z.2).2=y}=
      ∑' l,if f l then push (fun x => π {x}) (D.prob l) y else 0 := by
  let A (l : L) := if f l then (fun z : E × Noise E L => pick z.1 z.2) ⁻¹' {(l,y)} else ∅
  have union : {z : E × Noise E L | f (pick z.1 z.2).1=true ∧ (pick z.1 z.2).2=y}=⋃ l,A l := by
    ext z; simp only [mem_ofPred_eq,mem_iUnion]; constructor
    · rintro ⟨h,k⟩; refine ⟨(pick z.1 z.2).1,?_⟩
      dsimp only [A]; rw [if_pos h]; exact Prod.ext rfl k
    · rintro ⟨l,h⟩; cases hl : f l with
      | false => simp [A,hl] at h
      | true =>
        have he : pick z.1 z.2=(l,y) := by simpa [A,hl] using h
        simp [he,hl]
  have dis : Pairwise (fun k l => Disjoint (A k) (A l)) := by
    intro k l ne; cases hk : f k <;> cases hl : f l <;> simp [A,hk,hl]
    exact Disjoint.preimage _ (disjoint_singleton.mpr (fun h => ne (congrArg Prod.fst h)))
  have hm (l) : MeasurableSet (A l) := by cases h : f l <;> simp [A,h,measurable_event (measurableSet_singleton _)]
  rw [union,measure_iUnion dis hm]; apply tsum_congr; intro l
  cases h : f l <;> simp only [A,h,Bool.false_eq_true,↓reduceIte,measure_empty]
  exact D.edge π l y

theorem stationary (π : Measure E) [IsProbabilityMeasure π]
    (h : ∀ y,∑' l,push (fun x => π {x}) (D.prob l) y=π {y}) : HasLaw D.node.step π (π.prod D.noiseLaw) := by
  refine ⟨D.node.step_meas.aemeasurable,Measure.ext_of_singleton (fun y => ?_)⟩
  rw [Measure.map_apply D.node.step_meas (measurableSet_singleton _),← h]
  change (π.prod D.noiseLaw) {z | (pick z.1 z.2).2=y}=_
  simpa only [true_and,ite_true] using D.selected_flux π (fun _ => true) y

theorem output_flux (π : Measure E) [IsProbabilityMeasure π] (q : unitInterval)
    (h : ∀ y,(∑' l,if D.output l then push (fun x => π {x}) (D.prob l) y else 0)=
      (unitInterval.toNNReal q:ℝ≥0∞)*π {y}) : D.node.Flux π D.noiseLaw q :=
  fun y => (D.selected_flux π D.output y).trans (h y)

end Model
end LeanQueueingTheory.Markov.MarkedRows

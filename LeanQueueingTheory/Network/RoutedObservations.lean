import LeanQueueingTheory.Network.RoutedStationarity

/-! # Observable path cylinders and independent node configurations -/
namespace LeanQueueingTheory.Markov.MarkedRows.Model
open MeasureTheory ProbabilityTheory Set Network
open scoped ENNReal
variable {E L : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  [MeasurableSpace L] [Countable L] [MeasurableSingletonClass L] [Nonempty L]
  (D : Model E L) (π : Measure E) [IsProbabilityMeasure π]

def cylinder (n : ℕ) (x : ℕ → E) (l : ℕ → L) : Set (E × (ℕ → Noise E L)) :=
  {x 0} ×ˢ Set.pi (↑(Finset.range n)) (fun j => pick (x j) ⁻¹' {(l j,x (j+1))})

omit [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] [MeasurableSpace L] [Countable L]
  [MeasurableSingletonClass L] [Nonempty L] in
theorem follows {n : ℕ} {x : ℕ → E} {l : ℕ → L} {z : E × (ℕ → Noise E L)} (hz : z∈cylinder n x l) :
    ∀ j≤n,MarkedChain.after (fun s m => (pick s m).2) j z.1 z.2=x j := by
  intro j hj; induction j with
  | zero => exact hz.1
  | succ j ih =>
    rw [MarkedChain.after_succ_last,ih (by omega)]
    exact congrArg Prod.snd (hz.2 j (Finset.mem_range.mpr hj))

omit [Countable E] [Countable L] [IsProbabilityMeasure π] in
theorem cylinder_mass (n : ℕ) (x : ℕ → E) (l : ℕ → L) :
    (π.prod (Measure.infinitePi (fun _ : ℕ => D.noiseLaw))) (cylinder n x l)=
      π {x 0}*∏ j ∈ Finset.range n,D.prob (l j) (x j) (x (j+1)) := by
  rw [cylinder,Measure.prod_prod,Measure.infinitePi_pi (μ := fun _ : ℕ => D.noiseLaw) (s := Finset.range n) (t := fun j => pick (x j) ⁻¹' {(l j,x (j+1))}) (fun j _ => measurable_pick _ (measurableSet_singleton _))]
  simp only [D.picked_atom]

end LeanQueueingTheory.Markov.MarkedRows.Model

namespace LeanQueueingTheory.Network.RoutedNodes
open MeasureTheory ProbabilityTheory
variable {I Ω : Type*} {E : I → Type*} [Fintype I] [MeasurableSpace Ω] [∀ i,MeasurableSpace (E i)]
  {P : Measure Ω} [IsProbabilityMeasure P] (π : (i : I) → Measure (E i)) [∀ i,IsProbabilityMeasure (π i)]

theorem independent_at {X : Ω → Configuration E} (law : HasLaw X (Measure.pi π) P) :
    iIndepFun (fun i z => X z i) P :=
  (iIndepFun_iff_hasLaw_pi_pi (fun i => (measurePreserving_eval π i).hasLaw.comp law)).mpr law

end LeanQueueingTheory.Network.RoutedNodes

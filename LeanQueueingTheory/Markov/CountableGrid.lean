import LeanQueueingTheory.Markov.RegularTransition
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! # Observation paths of a regular countable continuous-time semigroup -/
namespace LeanQueueingTheory.Markov.CountableGenerator
open MeasureTheory ProbabilityTheory Set Preorder
open scoped NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
variable (C : CountableGenerator) (reg : C.Regular) (time : ℕ → ℝ≥0)

noncomputable def next (n : ℕ) : Kernel (Finset.Iic n → ℕ) ℕ :=
  (C.transition (time (n+1)-time n)).comap (fun x => x ⟨n,Finset.mem_Iic.mpr le_rfl⟩) (Measurable.of_discrete)

include reg in
private theorem next_markov (n : ℕ) : IsMarkovKernel (C.next time n) :=
  ⟨fun _ => (C.markov reg _).isProbabilityMeasure _⟩

noncomputable def gridLaw (π : Measure ℕ) : Measure (ℕ → ℕ) :=
  let := C.next_markov reg time
  Kernel.trajMeasure (X := fun _ => ℕ) π (C.next time)

instance grid_probability (π : Measure ℕ) [IsProbabilityMeasure π] : IsProbabilityMeasure (C.gridLaw reg time π) := by
  let := C.next_markov reg time
  unfold gridLaw; infer_instance

theorem grid_conditional (π : Measure ℕ) [IsProbabilityMeasure π] (n : ℕ) :
    condDistrib (fun x : ℕ → ℕ => x (n+1)) (frestrictLe n) (C.gridLaw reg time π)
      =ᵐ[(C.gridLaw reg time π).map (frestrictLe n)] C.next time n := by
  let := C.next_markov reg time
  exact Kernel.condDistrib_trajMeasure

theorem grid_initial (i : ℕ) :
    (C.gridLaw reg time (Measure.dirac i)).map (fun x => x 0)=Measure.dirac i := by
  let := C.next_markov reg time
  have eq : (fun x : ℕ → ℕ => x 0)=(fun y : Finset.Iic (0:ℕ) → ℕ => y ⟨0,Finset.mem_Iic.mpr le_rfl⟩) ∘ frestrictLe 0 := rfl
  rw [eq,←Measure.map_map (g := fun y : Finset.Iic (0:ℕ) → ℕ => y ⟨0,Finset.mem_Iic.mpr le_rfl⟩) (by fun_prop) (measurable_frestrictLe _)]
  rw [gridLaw,Kernel.trajMeasure,Measure.map_comp _ _ (measurable_frestrictLe _),Kernel.traj_map_frestrictLe]
  simp

theorem grid_refine (h : Monotone time) (a b c : ℕ) (ab : a≤b) (bc : b≤c) :
    C.transition (time c-time a) = C.transition (time c-time b) ∘ₖ C.transition (time b-time a) := by
  rw [←C.kernel_add,add_comm (time b-time a),tsub_add_tsub_cancel (h bc) (h ab)]

end LeanQueueingTheory.Markov.CountableGenerator

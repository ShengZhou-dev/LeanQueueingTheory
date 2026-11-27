import LeanQueueingTheory.Markov.Reversibility
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Stationary one-step paths and detailed balance on discrete state spaces -/
namespace LeanQueueingTheory.Markov.Reversibility
open ProbabilityTheory MeasureTheory Set
open scoped ENNReal
variable {E : Type*} [MeasurableSpace E] (K : Kernel E E) [IsMarkovKernel K]
  (π : Measure E) [IsProbabilityMeasure π]

/-- The joint distribution of the initial and next state is invariant under
reversing their order exactly when Mathlib's kernel reversibility holds. -/
theorem pair_symmetry_iff : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K ↔ K.IsReversible π := by
  rw [Measure.ext_prod_iff]
  have he (A B : Set E) : Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A := by ext x; simp [and_comm]
  constructor
  · intro h A B hA hB
    have hh := h hB hA
    simpa only [Measure.map_apply measurable_swap (hB.prod hA), he,
      Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hB hA] using hh
  · intro h A B hA hB
    rw [Measure.map_apply measurable_swap (hA.prod hB), he, Measure.compProd_apply_prod hA hB,
      Measure.compProd_apply_prod hB hA]
    exact h hB hA

theorem singleton_iff [Countable E] [MeasurableSingletonClass E] :
    K.IsReversible π ↔ ∀ i j, π {i} * K i {j} = π {j} * K j {i} := by
  have pair (i j : E) : (π ⊗ₘ K) {(i,j)} = π {i} * K i {j} := by
    rw [← singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton i)
      (measurableSet_singleton j), lintegral_singleton, mul_comm]
  have swap (i j : E) : ((π ⊗ₘ K).map Prod.swap) {(i,j)} = π {j} * K j {i} := by
    rw [Measure.map_apply measurable_swap (measurableSet_singleton _)]
    rw [show Prod.swap ⁻¹' {(i,j)} = {(j,i)} by ext x; cases x; simp [Prod.ext_iff, and_comm]]
    exact pair j i
  rw [← pair_symmetry_iff]
  constructor
  · intro h i j
    rw [← pair, ← swap, h]
  · intro h
    apply Measure.ext_of_singleton
    rintro ⟨i,j⟩
    rw [swap, pair, h]

theorem invariant_of_singleton [Countable E] [MeasurableSingletonClass E]
    (h : ∀ i j, π {i} * K i {j} = π {j} * K j {i}) : K.Invariant π :=
  ((singleton_iff K π).mpr h).invariant

end LeanQueueingTheory.Markov.Reversibility

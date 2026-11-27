import LeanQueueingTheory.Markov.LevelCriterion

/-! # An absorbing boundary when QBD communication is omitted -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath
open MeasureTheory ProbabilityTheory
open scoped NNReal

def isolatedStep : ℕ → ℕ
  | 0 => 0
  | n+1 => n+2

/-- Zero is closed while every positive level moves upward at rate one.
Its point mass is stationary at every time despite strictly upward bulk
drift. -/
theorem isolated_boundary :
    (∀ t,(Uniformization.transition (Kernel.deterministic isolatedStep Measurable.of_discrete) 1 t).Invariant
      (Measure.dirac 0)) ∧ (∀ n,isolatedStep (n+1)=n+2) := by
  constructor
  · intro t
    apply Uniformization.invariant
    change _ ∘ₘ Measure.dirac 0=Measure.dirac 0
    rw [Measure.dirac_bind (Kernel.measurable _)]
    rfl
  · intro n; rfl

end LeanQueueingTheory.Markov.QuasiBirthDeath

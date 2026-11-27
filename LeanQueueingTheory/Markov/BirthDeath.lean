import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Birth-death balance equations

These are algebraic balance equations on the nonnegative integers.
They do not construct a continuous-time Markov process or assert non-explosion.
`death 0` is unused: state zero has no downward transition.
-/
namespace LeanQueueingTheory.BirthDeath

/-- Adjacent states exchange equal mass per unit time. -/
def DetailedBalance (birth death weight : ℕ → ℝ) : Prop :=
  ∀ n, weight n * birth n = weight (n + 1) * death (n + 1)

/-- The boundary equation and all interior flow-conservation equations. -/
def GlobalBalance (birth death weight : ℕ → ℝ) : Prop :=
  weight 0 * birth 0 = weight 1 * death 1 ∧
  ∀ n, weight (n + 1) * (birth (n + 1) + death (n + 1)) =
    weight n * birth n + weight (n + 2) * death (n + 2)

/-- Adjacent detailed balance implies every birth-death global balance equation. -/
theorem DetailedBalance.globalBalance {birth death weight : ℕ → ℝ}
    (h : DetailedBalance birth death weight) : GlobalBalance birth death weight := by
  constructor
  · exact h 0
  · intro n
    rw [mul_add, ← h n, ← h (n + 1)]
    ring

/-- Global balance on a half-line implies detailed balance, using the boundary at zero. -/
theorem GlobalBalance.detailedBalance {birth death weight : ℕ → ℝ}
    (h : GlobalBalance birth death weight) : DetailedBalance birth death weight := by
  intro n
  induction n with
  | zero => exact h.1
  | succ n ih =>
      have hn := h.2 n
      rw [mul_add, ih] at hn
      exact (add_right_cancel (show
        weight (n + 1) * birth (n + 1) + weight (n + 1) * death (n + 1) =
        weight (n + 2) * death (n + 2) + weight (n + 1) * death (n + 1) by
          simpa [add_comm] using hn))

end LeanQueueingTheory.BirthDeath

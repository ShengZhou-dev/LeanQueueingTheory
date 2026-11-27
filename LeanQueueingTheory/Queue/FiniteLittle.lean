import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite discrete-time occupancy identity

For a finite cohort and a finite set of observation slots, total occupancy equals
summed observed residence times by double counting. This is the finite accounting
identity behind Little's law, not an asymptotic or stationary stochastic theorem.
Residence is clipped to the observation slots; arbitrary boundary crossings are allowed.
-/
namespace LeanQueueingTheory.FiniteLittle

open scoped BigOperators

variable {Customer Slot : Type*} [Fintype Customer] [Fintype Slot]

/-- Number of observed customers present at a given slot. -/
def occupancy (present : Customer → Slot → Bool) (t : Slot) : ℕ :=
  ∑ c, if present c t then 1 else 0

/-- Number of observed slots during which a customer is present. -/
def residence (present : Customer → Slot → Bool) (c : Customer) : ℕ :=
  ∑ t, if present c t then 1 else 0

/-- The two ways of counting customer-slot incidences agree. -/
theorem occupancy_sum_eq_residence_sum (present : Customer → Slot → Bool) :
    ∑ t, occupancy present t = ∑ c, residence present c := by
  unfold occupancy residence
  exact Finset.sum_comm

/-- A concrete interval convention: arrival is included and departure is excluded. -/
def intervalPresence {N T : ℕ} (arrival departure : Fin N → ℕ) : Fin N → Fin T → Bool :=
  fun c t => decide (arrival c ≤ t.val ∧ t.val < departure c)

/-- Mean occupancy equals cohort-per-slot rate times mean observed residence.
The rate counts the chosen cohort; it need not be the arrival rate in a clipped window. -/
theorem finite_little (present : Customer → Slot → Bool)
    (hC : Fintype.card Customer ≠ 0) (hT : Fintype.card Slot ≠ 0) :
    (∑ t, (occupancy present t : ℝ)) / Fintype.card Slot =
      ((Fintype.card Customer : ℝ) / Fintype.card Slot) *
        ((∑ c, (residence present c : ℝ)) / Fintype.card Customer) := by
  have count : (∑ t, (occupancy present t : ℝ)) =
      ∑ c, (residence present c : ℝ) := by
    exact_mod_cast occupancy_sum_eq_residence_sum present
  rw [count]
  have hc : (Fintype.card Customer : ℝ) ≠ 0 := by exact_mod_cast hC
  have ht : (Fintype.card Slot : ℝ) ≠ 0 := by exact_mod_cast hT
  field_simp

end LeanQueueingTheory.FiniteLittle

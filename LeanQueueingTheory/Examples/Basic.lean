import LeanQueueingTheory
import Mathlib.Tactic.NormNum

/-! Small consumers of the public API, including empty and zero-load boundaries. -/
namespace LeanQueueingTheory.Examples

open scoped BigOperators

/-- Four arrivals per time unit, five services per time unit. -/
def stableRates : MM1.Rates where
  arrival := 4
  service := 5
  arrival_nonneg := by norm_num
  service_pos := by norm_num
  stable := by norm_num

example : MM1.mass stableRates 0 = 1 / 5 := by
  norm_num [MM1.mass, MM1.Rates.rho, stableRates]

example : ∑' n : ℕ, (n : ℝ) * MM1.mass stableRates n = 4 := by
  rw [MM1.mean_eq_arrival_div_gap]
  norm_num [stableRates]

/-- Zero arrivals are allowed, and the mean population is zero. -/
def zeroArrival : MM1.Rates where
  arrival := 0
  service := 2
  arrival_nonneg := by norm_num
  service_pos := by norm_num
  stable := by norm_num

example : ∑' n : ℕ, (n : ℝ) * MM1.mass zeroArrival n = 0 := by
  rw [MM1.mean_eq_arrival_div_gap]
  norm_num [zeroArrival]

example : Lindley.waiting 0 (fun _ => 3) (fun _ => 2) 3 = 3 := by
  norm_num [Lindley.waiting]

example (n : ℕ) : Lindley.waiting 0 (fun _ => 2) (fun _ => 3) n = 0 :=
  Lindley.waiting_eq_zero_of_service_le_gap (fun _ => by norm_num) n

/-- Two customers occupy slots [0,2) and [1,4); the total is five customer-slots. -/
def twoCustomers : Fin 2 → Fin 5 → Bool :=
  FiniteLittle.intervalPresence (fun c => c.val) (fun c => if c.val = 0 then 2 else 4)

example : ∑ t, FiniteLittle.occupancy twoCustomers t = 5 := by decide

example : ∑ c, FiniteLittle.residence twoCustomers c = 5 := by decide

/-- A customer leaving after the window has only the observed residence counted. -/
example : FiniteLittle.residence
    (FiniteLittle.intervalPresence (N := 1) (T := 3) (fun _ => 1) (fun _ => 10)) 0 = 2 := by
  decide

/-- The accounting identity also covers an empty cohort. -/
example (present : Fin 0 → Fin 5 → Bool) : ∑ t, FiniteLittle.occupancy present t = 0 := by
  simp [FiniteLittle.occupancy]

end LeanQueueingTheory.Examples

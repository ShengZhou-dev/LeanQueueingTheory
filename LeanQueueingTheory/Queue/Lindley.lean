import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lindley's sample-path recursion

`gap n` is the time from arrival `n` to arrival `n + 1`, and `service n`
is customer `n`'s service requirement. No independence or distributional
assumptions are needed for these deterministic results.
-/

namespace LeanQueueingTheory.Lindley

/-- Waiting time in an FCFS single-server queue, with prescribed initial wait. -/
noncomputable def waiting (initial : ℝ) (service gap : ℕ → ℝ) : ℕ → ℝ
  | 0 => initial
  | n + 1 => max 0 (waiting initial service gap n + service n - gap n)

@[simp] theorem waiting_zero (initial : ℝ) (service gap : ℕ → ℝ) :
    waiting initial service gap 0 = initial := rfl

@[simp] theorem waiting_succ (initial : ℝ) (service gap : ℕ → ℝ) (n : ℕ) :
    waiting initial service gap (n + 1) =
      max 0 (waiting initial service gap n + service n - gap n) := rfl

/-- A nonnegative initial wait gives nonnegative waits at every arrival. -/
theorem waiting_nonneg {initial : ℝ} (h : 0 ≤ initial)
    (service gap : ℕ → ℝ) (n : ℕ) : 0 ≤ waiting initial service gap n := by
  cases n with
  | zero => exact h
  | succ n => exact le_max_left _ _

/-- Longer service, shorter gaps, or a larger initial backlog cannot reduce waiting. -/
theorem waiting_mono {w v : ℝ} {s t a b : ℕ → ℝ}
    (hw : w ≤ v) (hs : ∀ n, s n ≤ t n) (ha : ∀ n, b n ≤ a n) (n : ℕ) :
    waiting w s a n ≤ waiting v t b n := by
  induction n with
  | zero => exact hw
  | succ n ih =>
      apply max_le_max (le_refl 0)
      have := hs n
      have := ha n
      linarith

/-- If every job finishes within the next interarrival gap, no queue forms. -/
theorem waiting_eq_zero_of_service_le_gap {service gap : ℕ → ℝ}
    (h : ∀ n, service n ≤ gap n) (n : ℕ) : waiting 0 service gap n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [waiting_succ, ih, zero_add, max_eq_left (sub_nonpos.mpr (h n))]

/-- Exact condition for the next customer to have no wait. -/
theorem waiting_succ_eq_zero_iff (initial : ℝ) (service gap : ℕ → ℝ) (n : ℕ) :
    waiting initial service gap (n + 1) = 0 ↔
      waiting initial service gap n + service n ≤ gap n := by
  rw [waiting_succ, max_eq_left_iff, sub_nonpos]

/-- FCFS completion time: service starts after both arrival and previous completion. -/
noncomputable def completion (arrival previous service : ℝ) : ℝ :=
  max arrival previous + service

/-- The completion-time description gives the same Lindley update at the next arrival. -/
theorem completion_waiting_identity (arrival previous service next : ℝ) :
    max 0 (completion arrival previous service - next) =
      max 0 (max 0 (previous - arrival) + service - (next - arrival)) := by
  unfold completion
  by_cases h : previous ≤ arrival
  · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr h)]
    congr 1
    ring
  · have h' : arrival ≤ previous := le_of_lt (lt_of_not_ge h)
    rw [max_eq_right h', max_eq_right (sub_nonneg.mpr h')]
    congr 1
    ring

/-- A recurrence-only adapter for external FCFS/Lindley interfaces. The caller must
supply the initial-state and update identities; no external package is required. -/
theorem eq_waiting_of_recursion {initial : ℝ} {service gap v : ℕ → ℝ}
    (hzero : v 0 = initial)
    (hstep : ∀ n, v (n + 1) = max 0 (v n + service n - gap n)) :
    v = waiting initial service gap := by
  funext n
  induction n with
  | zero => exact hzero
  | succ n ih => rw [hstep, waiting_succ, ih]

end LeanQueueingTheory.Lindley

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Strict nonpreemptive priority waiting times
Classes are listed from highest to lowest priority. The residual workload is
common to all classes. The mean-value equation accounts for the work initially
ahead and the higher-priority arrivals during the tagged customer's wait.
-/
namespace LeanQueueingTheory.Queue.Priority

def load (a : ℕ → ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, a i

theorem load_step (a : ℕ → ℝ) (k : ℕ) : load a (k+1) = load a k + a k :=
  Finset.sum_range_succ ..

def MeanBalance (a W : ℕ → ℝ) (R : ℝ) (N : ℕ) : Prop :=
  ∀ k < N, W k = R + (∑ i ∈ Finset.range (k+1), a i * W i) + load a k * W k

/-- Solve all class mean-value equations simultaneously by tracking accumulated
work and telescoping the two consecutive reciprocal spare capacities. -/
theorem weighted_prefix {a W : ℕ → ℝ} {R : ℝ} {N : ℕ} (h : MeanBalance a W R N)
    (hs : ∀ k ≤ N, load a k < 1) (n : ℕ) (hn : n ≤ N) :
    R + (∑ i ∈ Finset.range n, a i * W i) = R / (1-load a n) := by
  induction n with
  | zero => simp [load]
  | succ n ih =>
    have hold := ih (by omega)
    have he := h n (by omega)
    rw [Finset.sum_range_succ] at he ⊢
    have h₁ := sub_pos.mpr (hs n (by omega))
    have h₂ := sub_pos.mpr (hs (n+1) hn)
    rw [load_step] at h₂ ⊢
    field_simp at hold ⊢
    linear_combination hold + a n * he

theorem class_wait {a W : ℕ → ℝ} {R : ℝ} {N : ℕ} (h : MeanBalance a W R N)
    (hs : ∀ k ≤ N, load a k < 1) (k : ℕ) (hk : k < N) :
    W k = R / ((1-load a k)*(1-load a (k+1))) := by
  have hb := h k hk
  have hw := weighted_prefix h hs (k+1) hk
  rw [hw] at hb
  field_simp [(sub_pos.mpr (hs k hk.le)).ne', (sub_pos.mpr (hs (k+1) hk)).ne'] at hb ⊢
  linear_combination hb

theorem conservation {a W : ℕ → ℝ} {R : ℝ} {N : ℕ} (h : MeanBalance a W R N)
    (hs : ∀ k ≤ N, load a k < 1) (hpos : 0 < load a N) :
    (∑ i ∈ Finset.range N, a i*W i) / load a N = R / (1-load a N) := by
  have he := weighted_prefix h hs N le_rfl
  field_simp [(sub_pos.mpr (hs N le_rfl)).ne', hpos.ne'] at he ⊢
  linarith only [he]

end LeanQueueingTheory.Queue.Priority

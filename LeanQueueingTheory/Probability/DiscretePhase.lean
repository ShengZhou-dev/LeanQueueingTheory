import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Kernel.Basic
import Mathlib.Tactic

/-! # Discrete phase-type approximation (course theorem 7.2)
A countdown chain on 0,…,m absorbs at zero, with deterministic unit decrements.
Its initial phase is random. In particular it realizes every distribution on
0,…,m exactly, including an atom at time zero.
-/
namespace LeanQueueingTheory.Probability.DiscretePhase
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

def step {m : ℕ} (i : Fin (m+1)) : Fin (m+1) := ⟨i.val-1, by omega⟩
def state (m k n : ℕ) : Fin (m+1) := ⟨min n m - k, by omega⟩

theorem state_succ (m k n : ℕ) : state m (k+1) n = step (state m k n) := by
  apply Fin.ext
  simp [state, step, Nat.sub_sub]

@[simp] theorem absorbing (m : ℕ) : step (0 : Fin (m+1)) = 0 := rfl

noncomputable def transition (m : ℕ) : Kernel (Fin (m+1)) (Fin (m+1)) :=
  Kernel.deterministic step Measurable.of_discrete

/-- Conditioning the next step on any event in the initial population space
gives the deterministic Markov kernel at the current phase. -/
theorem markov_step (P : Measure ℕ) (m k : ℕ) (H : Set ℕ) (D : Set (Fin (m+1))) :
    P (H ∩ state m (k+1) ⁻¹' D) =
      ∫⁻ n in H, transition m (state m k n) D ∂P := by
  have hm : MeasurableSet D := MeasurableSet.of_discrete
  rw [transition]
  simp_rw [Kernel.deterministic_apply' _ _ hm, ←state_succ]
  rw [show (fun n => D.indicator (fun _ => (1 : ENNReal)) (state m (k+1) n)) =
      (state m (k+1) ⁻¹' D).indicator (fun _ => 1) by ext x; rfl,
    lintegral_indicator MeasurableSet.of_discrete]
  simp [Set.inter_comm]

theorem absorbed_iff (m k n : ℕ) : state m k n = 0 ↔ min n m ≤ k := by
  rw [Fin.ext_iff]
  exact Nat.sub_eq_zero_iff_le

/-- First visit to state zero, characterized without a stopping-time convention. -/
theorem first_absorption (m n : ℕ) : IsLeast {k | state m k n = 0} (min n m) := by
  exact ⟨(absorbed_iff ..).2 le_rfl, fun _ h => (absorbed_iff ..).1 h⟩

theorem density (P : Measure ℕ) [IsProbabilityMeasure P] :
    TendstoInDistribution (fun m n : ℕ => min n m) atTop id (fun _ => P) P := by
  apply tendstoInDistribution_of_ae_tendsto (fun _ => Measurable.of_discrete.aemeasurable)
    measurable_id.aemeasurable
  apply ae_of_all
  intro n
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono (fun m h => (min_eq_left h).symm))

end LeanQueueingTheory.Probability.DiscretePhase

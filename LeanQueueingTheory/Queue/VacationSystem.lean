import LeanQueueingTheory.Queue.VacationResolvent
import LeanQueueingTheory.Queue.AdmissionFirstLaw
import LeanQueueingTheory.Markov.FiniteStationaryRow
import LeanQueueingTheory.Markov.RandomPeriodPath

/-! # The four finite-buffer vacation systems of Theorems 7.18–25 -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open BatchAdmission Markov Matrix Stage
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
variable (A : Input I (k+1)) (p : BatchAdmission.Policy) (v : VacationFlow.Policy) (D : Periods)

theorem stationary_exists [Nonempty I] (proper : IsUnit (A.jump p 0 0)) :
    ∃ w : State (k+1) I → ℝ, (∀ s,0≤w s) ∧ (∑ s,w s)=1 ∧ w ᵥ* embedded A p v D = w := by
  let : Nonempty (State (k+1) I) := ⟨((closing,0),Classical.arbitrary I)⟩
  exact FiniteInvariant.stationary_row _ (fun s => (embedded_stochastic A p v D proper s).1)
    (fun s => (embedded_stochastic A p v D proper s).2)

open Classical in
noncomputable def fromEnd (e : Stage → Level (k+1) → I → ℝ) (s : Position (k+1)) (b : I) : ℝ :=
  if admissible s then match s.1 with
    | closing => e busy 1 b
    | vacation => e closing 0 b + (if v=.multiple then e vacation 0 b else 0)
    | standby => if v=.single then e vacation 0 b else 0
    | setup => e vacation s.2 b + e standby s.2 b
    | busy => e closing s.2 b + e setup s.2 b + higher (fun n => e busy n b) s.2
  else 0

theorem entries_from_end (w : State (k+1) I → ℝ) (inv : w ᵥ* embedded A p v D=w) (s : State (k+1) I) :
    w s = fromEnd v (ending A p D w) s.1 s.2 := by
  classical
  by_cases h : admissible s.1
  · rw [fromEnd,if_pos h]; exact entries A p v D w inv s.1 h s.2
  · rw [fromEnd,if_neg h]; exact valid_entry A p v D w inv s h

/-- A closed recursion entirely in ending intensities. The genuine terminal
kernels keep the initial level and collect every overflow term at capacity. -/
theorem boundary_recursion (w : State (k+1) I → ℝ) (inv : w ᵥ* embedded A p v D=w) (m : Stage)
    (n : Level (k+1)) (b : I) :
    let e := ending A p D w
    e m n b = ∑ j, ∑ a, fromEnd v e (m,j) a * endpoint A p D ((m,j),a) (n,b) := by
  change (∑ j, ∑ a,w ((m,j),a)*_) = _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro a _
  exact congrArg (· * endpoint A p D ((m,j),a) (n,b)) (entries_from_end A p v D w inv ((m,j),a))

/-- The source rows of the residual transform use these same ending
intensities, including repeated empty vacations and an interrupted shutdown. -/
theorem residual_sources (w : State (k+1) I → ℝ) (inv : w ᵥ* embedded A p v D=w)
    (m : Stage) (hm : m=vacation ∨ m=setup ∨ m=busy) (θ : ℝ) (n : Level (k+1)) :
    source A p (duration D m) (starts w m) θ n =
      ConservativeGenerator.durationTransform (duration D m) θ • fromEnd v (ending A p D w) (m,n) -
        ending A p D w m n := by
  ext b
  change _ * w ((m,n),b) - _ = _ * _ - _
  rw [←ordinary_end A p v D w inv m hm n b,entries_from_end A p v D w inv ((m,n),b)]

theorem occupation_nonneg {K : ℕ} (A : Input I K) (p : BatchAdmission.Policy) (D : Periods)
    (proper : IsUnit (A.jump p 0 0)) (w : State K I → ℝ) (hw : ∀ s,0≤w s)
    (m : Stage) (b : I) : 0≤cycleOccup A p D w m b := by
  have proj (m : Stage) (b : I) : 0≤project (starts w m) b := Finset.sum_nonneg fun _ _ => hw _
  cases m with
  | closing => exact Finset.sum_nonneg fun a _ => mul_nonneg (proj closing a) ((A.stop p).residual_nonneg D.closing le_rfl _ _)
  | standby => exact Finset.sum_nonneg fun a _ => mul_nonneg (proj standby a) (A.emptyPotential_nonneg p proper a b)
  | vacation | setup | busy =>
    simp only [cycleOccup,project,vecMul,dotProduct,starts]
    apply Finset.sum_nonneg; intro n _; apply Finset.sum_nonneg; intro x _
    exact mul_nonneg (hw _) ((A.arrivalChain p).residual_nonneg _ le_rfl x (n,b))

end LeanQueueingTheory.Queue.VacationBoundary

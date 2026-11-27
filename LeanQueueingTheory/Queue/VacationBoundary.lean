import LeanQueueingTheory.Queue.AdmissionStop
import LeanQueueingTheory.Queue.VacationFlow

/-! # The embedded period-start chain for the finite BMAP vacation queue -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open Markov BatchAdmission Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option backward.isDefEq.respectTransparency false

inductive Stage | closing | vacation | standby | setup | busy
  deriving DecidableEq, Fintype
open Stage

structure Periods where
  closing : PeriodLaw
  vacation : PeriodLaw
  setup : PeriodLaw
  service : PeriodLaw

abbrev Position (K : ℕ) := Stage × Level K
abbrev State (K : ℕ) (I : Type*) := Position K × I

def leave {K : ℕ} (v : VacationFlow.Policy) (m : Stage) (n : Level K) : Position K :=
  match m with
  | closing => if n=0 then (vacation,0) else (busy,n)
  | vacation => if n=0 then (if v=.single then standby else vacation,0) else (setup,n)
  | standby => if n=0 then (closing,0) else (setup,n)
  | setup => if n=0 then (closing,0) else (busy,n)
  | busy => if n.val≤1 then (closing,0) else (busy,⟨n.val-1,by omega⟩)

def admissible {K : ℕ} (s : Position K) : Prop := match s.1 with
  | closing | vacation | standby => s.2=0
  | setup | busy => s.2≠0

theorem leave_admissible {K : ℕ} (v : VacationFlow.Policy) (m : Stage) (n : Level K) :
    admissible (leave v m n) := by
  cases v <;> cases m <;> simp only [leave] <;> split <;> simp_all [admissible] <;> omega

variable {K : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
variable (A : Input I K) (p : BatchAdmission.Policy) (v : VacationFlow.Policy) (D : Periods)

noncomputable def endpoint (x : State K I) (y : Level K × I) : ℝ :=
  match x.1.1 with
  | closing => A.closeTerminal p D.closing y.1 x.2 y.2
  | vacation => (A.arrivalChain p).terminal D.vacation (0,x.2) y
  | standby => A.idleFirst p y.1 x.2 y.2
  | setup => (A.arrivalChain p).terminal D.setup (x.1.2,x.2) y
  | busy => (A.arrivalChain p).terminal D.service (x.1.2,x.2) y

theorem endpoint_stochastic (proper : IsUnit (A.jump p 0 0)) (x : State K I) :
    (∀ y, 0≤endpoint A p D x y) ∧ ∑ y, endpoint A p D x y = 1 := by
  rcases x with ⟨⟨m,n⟩,a⟩
  cases m with
  | closing => exact (A.stop p).terminal_stochastic D.closing (0,a)
  | vacation => exact (A.arrivalChain p).terminal_stochastic D.vacation (0,a)
  | standby =>
    refine ⟨fun y => A.idleFirst_nonneg p proper y.1 a y.2,?_⟩
    rw [Fintype.sum_prod_type]; exact A.idleFirst_total p proper a
  | setup => exact (A.arrivalChain p).terminal_stochastic D.setup (n,a)
  | busy => exact (A.arrivalChain p).terminal_stochastic D.service (n,a)

noncomputable def embedded : Matrix (State K I) (State K I) ℝ := fun x y =>
  ∑ n, if leave v x.1.1 n = y.1 then endpoint A p D x (n,y.2) else 0

theorem embedded_stochastic (proper : IsUnit (A.jump p 0 0)) (x : State K I) :
    (∀ y, 0≤embedded A p v D x y) ∧ ∑ y, embedded A p v D x y = 1 := by
  constructor
  · intro y; exact Finset.sum_nonneg fun n _ => ite_nonneg ((endpoint_stochastic A p D proper x).1 _) le_rfl
  · rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [embedded]
    simp_rw [Finset.sum_comm (f := fun u n => if leave v x.1.1 n=u then endpoint A p D x (n,_) else 0),
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [Finset.sum_comm,←Fintype.sum_prod_type]
    exact (endpoint_stochastic A p D proper x).2

noncomputable def ending (w : State K I → ℝ) (m : Stage) (n : Level K) (b : I) :=
  ∑ k, ∑ a, w ((m,k),a) * endpoint A p D ((m,k),a) (n,b)

theorem arrival_balance (w : State K I → ℝ) (inv : w ᵥ* embedded A p v D = w) (y : State K I) :
    w y = ∑ m, ∑ n, if leave v m n=y.1 then ending A p D w m n y.2 else 0 := by
  rw [←congrFun inv y,vecMul,dotProduct,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [embedded,Finset.mul_sum,mul_ite,mul_zero]
  apply Finset.sum_congr rfl; intro m _
  simp_rw [Finset.sum_comm (f := fun a n => if leave v m n=y.1 then w ((m,_),a)*_ else 0)]
  rw [Finset.sum_comm]
  simp [ending,Finset.sum_ite_irrel]

theorem valid_entry (w : State K I → ℝ) (inv : w ᵥ* embedded A p v D = w)
    (y : State K I) (hy : ¬admissible y.1) : w y=0 := by
  rw [arrival_balance A p v D w inv y]
  have ne (m : Stage) (n : Level K) : leave v m n≠y.1 := fun eq => hy (eq ▸ leave_admissible v m n)
  simp [ne]

theorem empty_ending (w : State K I → ℝ) (inv : w ᵥ* embedded A p v D = w)
    (m : Stage) (hm : m=standby ∨ m=setup ∨ m=busy) (b : I) : ending A p D w m 0 b=0 := by
  rw [ending]
  apply Finset.sum_eq_zero; intro k _
  apply Finset.sum_eq_zero; intro a _
  rcases hm with rfl|rfl|rfl
  · simp [endpoint,Input.idleFirst]
  all_goals
    by_cases hk : k=0
    · subst k; rw [valid_entry A p v D w inv _ (by simp [admissible]),zero_mul]
    · have lt : (0:Level K) < k := Fin.pos_iff_ne_zero.mpr hk
      simp [endpoint,A.terminal_lower p _ lt]

end LeanQueueingTheory.Queue.VacationBoundary

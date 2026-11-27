import LeanQueueingTheory.Queue.VacationObservation

/-! # Admitted customer flux and changes of population during one period -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory Matrix Set Markov ConservativeGenerator BatchAdmission Stage
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ} (A : Input I K) (p : Policy)

def populationValue (x : Level K × I) : ℝ := x.1.val

noncomputable def gain (x : Level K × I) := ((A.arrivalChain p).G *ᵥ populationValue) x

omit [DecidableEq I] in
theorem gain_rate (n : Level K) (a : I) : gain A p (n,a)=
    ∑ b,∑ j, A.batch j a b*(admitted p n (j.val+1):ℝ) := by
  have adjust : gain A p (n,a)=∑ y : Level K × I,A.jump p n y.1 a y.2*((y.1.val:ℝ)-n.val) := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,A.row,zero_mul,sub_zero]; rfl
  rw [adjust,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  simp only [Input.jump,add_mul,Finset.sum_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
  rw [Finset.sum_comm (f:=fun m j => if target p n (j.val+1)=m then A.batch j a b*((m.val:ℝ)-n.val) else 0)]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,sub_self,mul_zero,zero_add]
  apply Finset.sum_congr rfl; intro j _
  rw [admitted,Nat.cast_sub (target_ge p n _)]

theorem ordinary_gain (L : PeriodLaw) (u : Level K × I → ℝ) :
    (u ᵥ* (A.arrivalChain p).residual L 0) ⬝ᵥ gain A p =
      (u ᵥ* (A.arrivalChain p).terminal L) ⬝ᵥ populationValue-u ⬝ᵥ populationValue := by
  change _ ⬝ᵥ ((A.arrivalChain p).G *ᵥ populationValue) = _
  rw [dotProduct_mulVec,vecMul_vecMul]
  have eq:=(A.arrivalChain p).residual_balance L (θ:=0) le_rfl
  simp [durationTransform] at eq
  rw [eq,vecMul_sub,vecMul_one,sub_dotProduct]

omit [DecidableEq I] in
/-- The empty-state occupation potential applies until the first accepted batch.
The diagonal endpoint contributes zero population. -/
theorem empty_gain (U : Matrix I I ℝ) (E : Level K → Matrix I I ℝ)
    (eq : ∀ n,n≠0 → U*A.jump p 0 n=E n) (a : I) :
    (∑ b,U a b * gain A p (0,b))=∑ n : Level K,∑ b,E n a b*(n.val:ℝ) := by
  simp only [gain,mulVec,dotProduct,Fintype.sum_prod_type,Input.arrivalChain,populationValue,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro n _
  by_cases hn : n=0
  · simp [hn]
  · rw [←eq n hn]
    simp only [Matrix.mul_apply,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm

theorem interrupted_gain (D : Periods) (a : I) :
    (∑ b,A.closeOccup p D.closing 0 a b*gain A p (0,b))=
      ∑ n : Level K,∑ b,A.closeTerminal p D.closing n a b*(n.val:ℝ) :=
  empty_gain A p _ _ (fun n hn => (A.interrupted p D.closing (n:=n) hn).symm) a

theorem idle_gain (a : I) :
    (∑ b,A.emptyPotential p a b*gain A p (0,b))=
      ∑ n : Level K,∑ b,A.idleFirst p n a b*(n.val:ℝ) :=
  empty_gain A p _ _ (fun n hn => by simp [Input.idleFirst,hn]) a

end LeanQueueingTheory.Queue.VacationBoundary

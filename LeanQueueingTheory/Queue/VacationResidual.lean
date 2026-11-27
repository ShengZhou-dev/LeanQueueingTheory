import LeanQueueingTheory.Queue.VacationNormalization
import LeanQueueingTheory.Markov.PeriodOccupation

/-! # Residual-duration transform recursion for every admission rule and level -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open BatchAdmission Markov Matrix
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ} (A : Input I K) (p : BatchAdmission.Policy)
variable (D : PeriodLaw) (u : Level K × I → ℝ)

noncomputable def observed (θ : ℝ) (n : Level K) (b : I) := (u ᵥ* (A.arrivalChain p).residual D θ) (n,b)
noncomputable def source (θ : ℝ) (n : Level K) (b : I) :=
  ConservativeGenerator.durationTransform D θ * u (n,b) - (u ᵥ* (A.arrivalChain p).terminal D) (n,b)

theorem level_transform {θ : ℝ} (hθ : 0≤θ) (n : Level K) :
    observed A p D u θ n ᵥ* (-(θ • 1+A.jump p n n)) =
      source A p D u θ n + ∑ j ∈ Finset.Iio n, observed A p D u θ j ᵥ* A.jump p j n := by
  let r := observed A p D u θ
  have e := congrArg (fun M : Matrix (Level K × I) (Level K × I) ℝ => u ᵥ* M)
    ((A.arrivalChain p).residual_balance D hθ)
  simp only [←vecMul_vecMul,vecMul_add,vecMul_smul,vecMul_one,vecMul_sub] at e
  let f := fun j => r j ᵥ* A.jump p j n
  have hs : (∑ j,f j) = (∑ j ∈ Finset.Iio n,f j)+f n := by
    rw [add_comm (∑ j ∈ Finset.Iio n,f j) (f n),←Finset.sum_insert (s := Finset.Iio n) (a := n) (f := f) (by simp)]
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have lt : n < j := by simp at hj; omega
    simp [f,A.lower p lt]
  ext b
  have h := congrFun e (n,b)
  have eg : ((u ᵥ* (A.arrivalChain p).residual D θ) ᵥ* (A.arrivalChain p).G) (n,b)=(∑ j,f j) b := by
    simp only [Finset.sum_apply,f,r,observed,vecMul,dotProduct,Fintype.sum_prod_type,Input.arrivalChain]
  change θ*r n b + _ = (u ᵥ* (A.arrivalChain p).terminal D) (n,b) - ConservativeGenerator.durationTransform D θ * u (n,b) at h
  rw [eg,hs] at h
  simp only [vecMul_neg,vecMul_add,vecMul_smul,vecMul_one,Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change -(θ*r n b+f n b) = source A p D u θ n b + (∑ j ∈ Finset.Iio n,f j) b
  change θ*r n b+((∑ j ∈ Finset.Iio n,f j) b + f n b) = _ at h
  unfold source; linarith

theorem level_solve {θ : ℝ} (hθ : 0≤θ) (n : Level K) (U : Matrix I I ℝ)
    (regular : (-(θ • 1+A.jump p n n))*U=1) :
    observed A p D u θ n =
      (source A p D u θ n + ∑ j ∈ Finset.Iio n, observed A p D u θ j ᵥ* A.jump p j n) ᵥ* U := by
  rw [←level_transform A p D u hθ n,vecMul_vecMul,regular,vecMul_one]

/-- The scalar last level at zero discount also covers singular diagonal blocks. -/
theorem full_mass :
    (∑ b, observed A p D u 0 (Fin.last K) b) =
      (∑ x,u x)*(∫ t, t ∂D.law) - ∑ j : Fin K, ∑ b, observed A p D u 0 j.castSucc b := by
  have total : (∑ j,∑ b,observed A p D u 0 j b) = (∑ x,u x)*(∫ t,t ∂D.law) := by
    rw [←Fintype.sum_prod_type (f := fun y : Level K × I => observed A p D u 0 y.1 y.2),Finset.sum_mul]
    simp only [observed,vecMul,dotProduct]
    rw [Finset.sum_comm]; simp only [←Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; congr 1
    exact (A.arrivalChain p).time_row D x
  rw [Fin.sum_univ_castSucc] at total; linarith

end LeanQueueingTheory.Queue.VacationBoundary

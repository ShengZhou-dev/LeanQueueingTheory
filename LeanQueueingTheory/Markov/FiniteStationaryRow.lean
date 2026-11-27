import LeanQueueingTheory.Markov.FiniteInvariant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Stationary rows of finite stochastic matrices, including reducible chains

A nonzero signed left fixed vector exists by singularity. Taking its absolute
value gives a subinvariant row, and conservation of the sum forces equality.
-/
namespace LeanQueueingTheory.Markov.FiniteInvariant
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem conservative_singular (G : Matrix I I ℝ) (h : ∀ i, ∑ j,G i j=0) : ¬IsUnit G := by
  intro hu
  have e : G *ᵥ (fun _ => (1:ℝ))=G *ᵥ 0 := by
    ext i; simp [mulVec,dotProduct,h]
  have no := congrFun ((mulVec_injective_iff_isUnit.mpr hu) e) (Classical.arbitrary I)
  exact one_ne_zero no

theorem stationary_row (P : Matrix I I ℝ) (nn : ∀ i j,0≤P i j) (rows : ∀ i,∑ j,P i j=1) :
    ∃ w : I → ℝ, (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ w ᵥ* P=w := by
  classical
  have singular : ¬ IsUnit (1-P) := conservative_singular _ fun i => by
    simp [Matrix.one_apply,Finset.sum_sub_distrib,rows]
  obtain ⟨x,y,eq,ne⟩ := Function.not_injective_iff.mp (vecMul_injective_iff_isUnit.not.mpr singular)
  let z := x-y
  have nz : z≠0 := sub_ne_zero.mpr ne
  have balance : z ᵥ* P = z := by
    have h : z ᵥ* (1-P)=0 := by rw [show z=x-y from rfl,sub_vecMul,eq,sub_self]
    rw [vecMul_sub,vecMul_one,sub_eq_zero] at h; exact h.symm
  let a := fun i => |z i|
  have le (j : I) : a j ≤ (a ᵥ* P) j := by
    calc
      _ = |∑ i,z i*P i j| := congrArg abs (congrFun balance j).symm
      _ ≤ ∑ i,|z i*P i j| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp only [abs_mul,abs_of_nonneg (nn _ _)]; rfl
  have same : ∑ j, ((a ᵥ* P) j-a j)=0 := by
    rw [Finset.sum_sub_distrib]
    simp only [vecMul,dotProduct]
    rw [Finset.sum_comm]; simp only [←Finset.mul_sum,rows,mul_one,sub_self]
  have ha : a ᵥ* P=a := by
    ext i
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (le j))).mp same i (Finset.mem_univ i))
  have pos : 0 < ∑ i,a i := by
    obtain ⟨i,hi⟩ : ∃ i,z i≠0 := by simpa only [Ne,funext_iff,Pi.zero_apply,not_forall] using nz
    exact (abs_pos.mpr hi).trans_le (Finset.single_le_sum (f := a) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨(∑ i,a i)⁻¹ • a,fun i => mul_nonneg (inv_pos.mpr pos).le (abs_nonneg _),?_,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum,inv_mul_cancel₀ pos.ne']
  · rw [smul_vecMul,ha]

end LeanQueueingTheory.Markov.FiniteInvariant

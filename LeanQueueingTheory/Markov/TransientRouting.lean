import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # Inverse positivity for a finite transient routing matrix

At each state the missing row mass is the probability of leaving. Every
state may reach a leaking row through positive edges. A maximum principle
then gives an invertible traffic matrix with a nonnegative inverse.
-/
namespace LeanQueueingTheory.Markov
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

structure TransientRouting (P : Matrix I I ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  row_le : ∀ i, ∑ j, P i j ≤ 1
  escapes : ∀ i, ∃ o, Relation.ReflTransGen (fun i j => 0 < P i j) i o ∧ ∑ j, P o j < 1

namespace TransientRouting
variable {P : Matrix I I ℝ} (H : TransientRouting P)
include H

omit [DecidableEq I] in
/-- A subharmonic vector with zero exterior boundary is nonpositive. -/
theorem maximum (v : I → ℝ) (hv : v ≤ P *ᵥ v) : v ≤ 0 := by
  classical
  intro i
  by_contra! hi
  let : Nonempty I := ⟨i⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  let m := v a
  have bound (j : I) : v j ≤ m := ha j (Finset.mem_univ j)
  have hm : 0 < m := lt_of_lt_of_le hi (bound i)
  let loss := fun k j => P k j*(m-v j)
  have nn (k j : I) : 0 ≤ loss k j := mul_nonneg (H.nonneg k j) (sub_nonneg.mpr (bound j))
  have losses (k : I) (hk : v k=m) : (∑ j, loss k j) + (1-∑ j, P k j)*m ≤ 0 := by
    have h := hv k
    change v k ≤ ∑ j, P k j*v j at h
    rw [hk] at h
    simp only [loss,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    linarith only [h]
  have propagate {k j : I} (hk : v k = m) (hedge : 0 < P k j) : v j = m := by
    have h := losses k hk
    have le := Finset.single_le_sum (fun j _ => nn k j) (Finset.mem_univ j)
    have hd := mul_nonneg (sub_nonneg.mpr (H.row_le k)) hm.le
    have hz : loss k j = 0 := by linarith only [h,le,hd,nn k j]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hedge.ne')).symm
  obtain ⟨o,path,leak⟩ := H.escapes a
  have ho : v o = m := by
    clear leak
    induction path with
    | refl => rfl
    | tail _ edge ih => exact propagate ih edge
  have h := losses o ho
  exact (not_lt_of_ge h) (add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun j _ => nn o j))
    (mul_pos (sub_pos.mpr leak) hm))

theorem inverse_nonneg_of_rhs {v : I → ℝ} (hv : 0 ≤ (1-P) *ᵥ v) : 0 ≤ v := by
  have h : -v ≤ P *ᵥ (-v) := by
    rw [mulVec_neg]
    rw [sub_mulVec,one_mulVec] at hv
    intro i
    have hi := hv i
    change 0 ≤ v i - (P *ᵥ v) i at hi
    change -v i ≤ -((P *ᵥ v) i)
    linarith
  exact neg_nonpos.mp (H.maximum _ h)

theorem invertible : IsUnit (1-P) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w he
  have h (x y : I → ℝ) (hxy : (1-P) *ᵥ x = (1-P) *ᵥ y) : y ≤ x := by
    apply sub_nonneg.mp
    apply H.inverse_nonneg_of_rhs
    rw [mulVec_sub,hxy,sub_self]
  exact le_antisymm (h w v he.symm) (h v w he)

theorem inverse_nonnegative (i j : I) : 0 ≤ (1-P)⁻¹ i j := by
  have hdet := ((1-P).isUnit_iff_isUnit_det).mp H.invertible
  let v := fun k => (1-P)⁻¹ k j
  have hv : (1-P) *ᵥ v = fun k => (1 : Matrix I I ℝ) k j := by
    funext k
    exact congrArg (fun A : Matrix I I ℝ => A k j) (Matrix.mul_nonsing_inv (1-P) hdet)
  have hz : 0 ≤ (1-P) *ᵥ v := by rw [hv]; intro k; simp [Matrix.one_apply]; positivity
  exact (H.inverse_nonneg_of_rhs hz) i

end TransientRouting
end LeanQueueingTheory.Markov

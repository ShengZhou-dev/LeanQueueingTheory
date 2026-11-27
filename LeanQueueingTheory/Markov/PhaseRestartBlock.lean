import LeanQueueingTheory.Markov.PhaseRandomSum
import LeanQueueingTheory.Markov.DiscretePH

/-! # Transience under restart controlled by a second phase chain -/
namespace LeanQueueingTheory.Markov.PhaseType.RandomSum
open Matrix
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in
theorem block_action (T : Matrix I I ℝ) (e a : I → ℝ) (S : Matrix J J ℝ)
    (v : I × J → ℝ) (i : I) (j : J) :
    (block T e a S *ᵥ v) (i,j) = (T *ᵥ (fun k => v (k,j))) i +
      e i * (S *ᵥ fun l => a ⬝ᵥ fun k => v (k,l)) j := by
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,block,add_mul,Finset.sum_add_distrib,
    ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [DecidableEq I] in
theorem block_row (T : Matrix I I ℝ) (e a : I → ℝ) (S : Matrix J J ℝ) (i : I) (j : J) :
    (∑ k, block T e a S (i,j) k) = (∑ k, T i k) + e i*(∑ k, a k)*(∑ l, S j l) := by
  simpa only [mulVec,dotProduct,mul_one,one_mul,← Finset.sum_mul,mul_left_comm,mul_comm,mul_assoc]
    using block_action T e a S (fun _ => 1) i j

/-- On the nullspace of the combined operator, the severity coordinate
is constant because the base resolvent takes the exit column to one.
The count-chain resolvent then forces that constant to vanish. -/
theorem block_unit (b : ℝ) (T : Matrix I I ℝ) (e a : I → ℝ) (S : Matrix J J ℝ)
    (ht : IsUnit (b • 1-T)) (he : (b • 1-T) *ᵥ (fun _ => (1:ℝ)) = e)
    (hs : IsUnit (1-(∑ i, a i) • S)) : IsUnit (b • 1-block T e a S) := by
  let G := b • (1 : Matrix (I × J) (I × J) ℝ)-block T e a S
  have kernel (v : I × J → ℝ) (hv : G *ᵥ v = 0) : v = 0 := by
    let y := S *ᵥ fun l => a ⬝ᵥ fun k => v (k,l)
    have const (j : J) : (fun k => v (k,j)) = fun _ => y j := by
      apply Matrix.mulVec_injective_iff_isUnit.mpr ht
      rw [show (fun _ : I => y j) = y j • (fun _ => (1:ℝ)) by ext; simp,mulVec_smul,he]
      rw [sub_mulVec,smul_mulVec,one_mulVec]
      ext i
      have h := congrFun hv (i,j)
      simp only [G,sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
        Pi.zero_apply,block_action] at h
      change b*v (i,j)-((T *ᵥ fun k => v (k,j)) i+e i*y j)=0 at h
      change b*v (i,j)-(T *ᵥ fun k => v (k,j)) i = y j*e i
      linarith only [h]
    have vv (k : I) (j : J) : v (k,j) = y j := congrFun (const j) k
    have yy : y = 0 := by
      apply Matrix.mulVec_injective_iff_isUnit.mpr hs
      rw [mulVec_zero,sub_mulVec,one_mulVec,smul_mulVec,sub_eq_zero]
      ext j
      change (∑ l, S j l * ∑ i, a i*v (i,l)) = (∑ i, a i)*(∑ l, S j l*y l)
      simp_rw [vv,← Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    ext ⟨i,j⟩
    rw [vv,yy]; rfl
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w equal
  exact sub_eq_zero.mp (kernel (v-w) (by rw [mulVec_sub,equal,sub_self]))

end LeanQueueingTheory.Markov.PhaseType.RandomSum

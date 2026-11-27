import LeanQueueingTheory.Queue.BatchAdmission
import LeanQueueingTheory.Markov.FiniteExponentialKernel
import LeanQueueingTheory.Markov.PhaseTensorKernel

/-! # A finite-buffer batch arrival process with observable background phases

The last positive-batch matrix collects every size strictly greater than
capacity. Under whole-batch admission these marks leave the queue length
fixed, while their phase transition still takes place.
-/
namespace LeanQueueingTheory.Queue.BatchAdmission
open Matrix Markov Markov.PhaseType
open scoped Kronecker
variable {K : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

structure Input (I : Type*) [Fintype I] (K : ℕ) where
  silent : Matrix I I ℝ
  batch : Level K → Matrix I I ℝ
  off : ∀ i j, i ≠ j → 0 ≤ silent i j
  nonneg : ∀ b i j, 0 ≤ batch b i j
  balanced : ∀ i, (∑ j, silent i j) + ∑ b, ∑ j, batch b i j = 0

namespace Input
variable (A : Input I K) (p : Policy)
noncomputable def jump (i n : Level K) : Matrix I I ℝ := fun a b =>
  (if i=n then A.silent a b else 0) + ∑ k, if target p i (k.val+1)=n then A.batch k a b else 0

omit [DecidableEq I] in
theorem lower {i n : Level K} (h : n < i) : A.jump p i n = 0 := by
  ext a b
  have hn (k : Level K) : target p i (k.val+1) ≠ n := (h.trans_le (target_ge ..)).ne'
  simp [jump,h.ne',hn]

omit [DecidableEq I] in
theorem jump_nonneg {i n : Level K} {a b : I} (ne : (i,a) ≠ (n,b)) : 0 ≤ A.jump p i n a b := by
  refine add_nonneg ?_ (Finset.sum_nonneg (fun k _ => ite_nonneg (A.nonneg k a b) le_rfl))
  by_cases h : i=n
  · rw [if_pos h]; exact A.off _ _ (fun he => ne (Prod.ext h he))
  · rw [if_neg h]

omit [DecidableEq I] in
theorem row (i : Level K) (a : I) : (∑ q : Level K × I, A.jump p i q.1 a q.2) = 0 := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [jump,Finset.sum_add_distrib]
  simp_rw [Finset.sum_comm (f := fun n k => if target p i (k.val+1)=n then A.batch k a _ else 0)]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [Finset.sum_comm (f := fun b k => A.batch k a b)]
  exact A.balanced a

noncomputable def arrivalChain : ConservativeGenerator (Level K × I) where
  G x y := A.jump p x.1 y.1 x.2 y.2
  off := by rintro ⟨i,a⟩ ⟨n,b⟩; exact A.jump_nonneg p
  balanced := by rintro ⟨i,a⟩; exact A.row p i a

omit [DecidableEq I] in
theorem diagonal_row (n : Level K) (a : I) : ∑ b, A.jump p n n a b ≤ 0 := by
  have h := A.row p n a
  rw [Fintype.sum_prod_type] at h
  rw [← h]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ n)]
  apply le_add_of_nonneg_left
  apply Finset.sum_nonneg
  intro m hm
  exact Finset.sum_nonneg (fun b _ => A.jump_nonneg p (fun e => (Finset.mem_erase.mp hm).1 (congrArg Prod.fst e).symm))

/-- For a given level transition, the only simultaneous change permitted
is the batch mark's change of the arrival phase. The service clock evolves
independently at the current level. -/
theorem combined_block (S : Representation J) (i n : Level K) (a b : I) (j l : J) :
    sumGenerator (A.arrivalChain p).G S.generator ((i,a),j) ((n,b),l) =
      generator p A.silent A.batch S.generator i n (a,j) (b,l) := by
  classical
  change A.jump p i n a b*(1:Matrix J J ℝ) j l +
    (1:Matrix (Level K × I) (Level K × I) ℝ) (i,a) (n,b)*S.generator j l = _
  have piece (k : Level K) :
      (if target p i (k.val+1)=n then A.batch k a b else 0)*(1:Matrix J J ℝ) j l =
      (if target p i (k.val+1)=n then A.batch k ⊗ₖ (1:Matrix J J ℝ) else 0) (a,j) (b,l) := by
    by_cases h : target p i (k.val+1)=n <;> simp [h]
  simp only [generator,Matrix.add_apply,Matrix.sum_apply,jump,add_mul,Finset.sum_mul,piece]
  by_cases e : i=n
  · subst n; simp [Matrix.one_apply,add_right_comm]
  · simp [Matrix.one_apply,e]


end Input
end LeanQueueingTheory.Queue.BatchAdmission

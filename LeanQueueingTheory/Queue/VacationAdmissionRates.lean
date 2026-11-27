import LeanQueueingTheory.Markov.TypicalBatch
import LeanQueueingTheory.Queue.VacationCalendar

/-! # Group and customer sampling under finite-buffer batch admission -/
namespace LeanQueueingTheory.Queue.BatchAdmission
open Markov Matrix
open scoped ENNReal
variable {K : ℕ}

def admitted (p : Policy) (i : Level K) (size : ℕ) := (target p i size).val-i.val

theorem partial_count (i : Level K) (size : ℕ) :
    admitted .partialBatch i size=min size (K-i.val) := by
  change min K (i.val+size)-i.val=_; omega

theorem whole_count (i : Level K) (size : ℕ) :
    admitted .wholeBatch i size=if size≤K-i.val then size else 0 := by
  have hi:=i.isLt
  by_cases h : size≤K-i.val
  · simp [admitted,target,h,show i.val+size≤K by omega]
  · simp [admitted,target,h,show ¬i.val+size≤K by omega]

theorem count_le_size (p : Policy) (i : Level K) (size : ℕ) : admitted p i size≤size := by
  cases p <;> simp [partial_count,whole_count]; split <;> omega

theorem group_loss_partial (i : Level K) (k : ℕ) : admitted .partialBatch i (k+1)=0 ↔ i=Fin.last K := by
  have hi:=i.isLt
  rw [partial_count,Fin.ext_iff]; change min (k+1) (K-i.val)=0 ↔ i.val=K; omega

theorem group_loss_whole (i : Level K) (k : ℕ) : admitted .wholeBatch i (k+1)=0 ↔ K-i.val<k+1 := by
  rw [whole_count]; split <;> omega

/-- Every position among the admitted customers receives one unit of sampling weight. -/
noncomputable def positions (q : ℝ≥0∞) (size : ℕ) := ∑ l ∈ Finset.range size,q^l

theorem positions_one (size : ℕ) : positions 1 size=size := by simp [positions]

theorem positions_succ (q : ℝ≥0∞) (size : ℕ) : positions q (size+1)=positions q size+q^size :=
  Finset.sum_range_succ ..

/-- The oversized batch in (7.6.163) has a first customer who enters. -/
theorem oversized_example :
    positions 1 (admitted .partialBatch (0 : Level 1) 2)=1 ∧
    (if 2≤(1:ℕ) then positions 1 2 else 0)=0 ∧
    admitted .wholeBatch (0 : Level 1) 2=0 := by
  norm_num [partial_count,whole_count,positions_one]

variable {I : Type*} [Fintype I] (B : BatchMarkov I)

/-- An observable with a constant value above capacity can use the exact
finite generator buckets, including the overflow matrix. -/
theorem marked_buckets (i j : I) (f : ℕ → ℝ≥0∞) (tail : ∀ k,K≤k → f k=f K) :
    (∑ b : Level K,ENNReal.ofReal (bucket K B.batch b i j)*f b.val)=
      ∑' k,ENNReal.ofReal (B.batch k i j)*f k := by
  rw [Fin.sum_univ_castSucc]
  simp only [bucket,Fin.val_castSucc,Fin.is_lt,if_true,Fin.val_last,lt_self_iff_false,if_false]
  rw [Fin.sum_univ_eq_sum_range (fun k => ENNReal.ofReal (B.batch k i j)*f k),
    ENNReal.ofReal_tsum_of_nonneg (fun k => B.nonneg (k+K) i j) ((summable_nat_add_iff K).mpr (B.summable i j)),
    ←ENNReal.tsum_mul_right]
  let g := fun k => ENNReal.ofReal (B.batch k i j)*f k
  have eq : (∑' k,ENNReal.ofReal (B.batch (k+K) i j)*f K)=∑' k,g (k+K) :=
    tsum_congr fun k => by simp only [g,tail (k+K) (Nat.le_add_left K k)]
  rw [eq]; exact (ENNReal.summable (f:=fun k => g (k+K))).hasSum.sum_range_add.tsum_eq.symm

theorem admitted_buckets (p : Policy) (n : Level K) (a b : I) (f : ℕ → ℝ≥0∞) :
    (∑ j : Level K,ENNReal.ofReal (bucket K B.batch j a b)*f (admitted p n (j.val+1)))=
      ∑' k,ENNReal.ofReal (B.batch k a b)*f (admitted p n (k+1)) :=
  marked_buckets (K:=K) B a b (fun k => f (admitted p n (k+1))) fun k hk => by
    simp only [admitted,target_tail p n k hk]

end LeanQueueingTheory.Queue.BatchAdmission

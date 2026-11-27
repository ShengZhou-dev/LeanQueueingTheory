import LeanQueueingTheory.Queue.BatchServiceBlocks

/-! # Reducing summable batch rates to a finite-capacity admission process -/
namespace LeanQueueingTheory.Queue.BatchAdmission
open Matrix
variable {I : Type*} [Fintype I]

/-- Index zero represents a batch of one. The final bucket contains all
batch sizes strictly exceeding capacity, also for unbounded batch size distributions. -/
noncomputable def bucket (K : ℕ) (D : ℕ → Matrix I I ℝ) (b : Level K) : Matrix I I ℝ :=
  fun i j => if b.val < K then D b.val i j else ∑' k, D (k+K) i j

omit [Fintype I] in
theorem sum_bucket (K : ℕ) (D : ℕ → Matrix I I ℝ) (i j : I)
    (hs : Summable (fun k => D k i j)) :
    ∑ b, bucket K D b i j = ∑' k, D k i j := by
  rw [Fin.sum_univ_castSucc]
  simp only [bucket,Fin.val_castSucc,Fin.is_lt,if_true,Fin.val_last,lt_self_iff_false,if_false]
  rw [Fin.sum_univ_eq_sum_range (fun k => D k i j)]
  exact hs.sum_add_tsum_nat_add K

noncomputable def Input.fromSeries (K : ℕ) (D0 : Matrix I I ℝ) (D : ℕ → Matrix I I ℝ)
    (off : ∀ i j, i ≠ j → 0 ≤ D0 i j) (nonneg : ∀ k i j, 0 ≤ D k i j)
    (hs : ∀ i j, Summable (fun k => D k i j))
    (balanced : ∀ i, (∑ j, D0 i j) + ∑ j, ∑' k, D k i j = 0) : Input I K where
  silent := D0
  batch := bucket K D
  off := off
  nonneg b i j := ite_nonneg (nonneg ..) (tsum_nonneg fun _ => nonneg ..)
  balanced i := by
    rw [Finset.sum_comm]
    simp only [sum_bucket K D _ _ (hs ..)]
    exact balanced i

/-- Above capacity all marks have the same level effect, with each mark's
background phase rate retained by the bucket. -/
theorem target_tail (p : Policy) {K : ℕ} (i : Level K) (k : ℕ) (h : K ≤ k) :
    target p i (k+1) = target p i (K+1) := by
  have bound := i.isLt
  cases p with
  | partialBatch =>
    apply Fin.ext
    change min K (i.val+(k+1)) = min K (i.val+(K+1))
    omega
  | wholeBatch =>
    simp only [target,dif_neg (show ¬i.val+(k+1) ≤ K by omega),
      dif_neg (show ¬i.val+(K+1) ≤ K by omega)]

end LeanQueueingTheory.Queue.BatchAdmission

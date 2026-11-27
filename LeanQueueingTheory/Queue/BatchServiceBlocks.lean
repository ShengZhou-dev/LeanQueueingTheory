import LeanQueueingTheory.Queue.BatchServicePeriod

/-! # Interior and boundary blocks for the two batch-admission policies -/
namespace LeanQueueingTheory.Queue.BatchAdmission.Input
open Matrix Markov Markov.PhaseType
open scoped Kronecker
variable {K : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (A : Input I K) (S : Representation J)

omit [DecidableEq I] in
theorem jump_single (p : Policy) (i n : Level K) (lt : i<n)
    (interior : p = .wholeBatch ∨ n < Fin.last K) :
    A.jump p i n = A.batch ⟨n.val-i.val-1,by omega⟩ := by
  let k : Level K := ⟨n.val-i.val-1,by omega⟩
  have hit (b : Level K) : target p i (b.val+1) = n ↔ b=k := by
    have l : i.val < n.val := lt
    have bound := n.isLt
    rw [Fin.ext_iff,Fin.ext_iff]
    change (target p i (b.val+1)).val=n.val ↔ b.val=n.val-i.val-1
    cases p with
    | partialBatch =>
      have h : n.val < K := (interior.resolve_left (by decide) : n < Fin.last K)
      change min K (i.val+(b.val+1))=n.val ↔ _
      omega
    | wholeBatch =>
      simp only [target]
      split <;> (try dsimp only) <;> omega
  ext a b
  simp only [jump,if_neg lt.ne,zero_add,hit,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

omit [DecidableEq I] in
theorem partial_top (i : Level K) (lt : i<Fin.last K) :
    A.jump .partialBatch i (Fin.last K) =
      ∑ k : Level K, if K-i.val ≤ k.val+1 then A.batch k else 0 := by
  ext a b
  simp [jump,lt.ne,partial_full,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  split <;> rfl

omit [DecidableEq I] in
theorem partial_diagonal (n : Level K) :
    A.jump .partialBatch n n =
      A.silent + if n=Fin.last K then (∑ k, A.batch k) else 0 := by
  ext a b
  by_cases h : n=Fin.last K
  · subst n; simp [jump,partial_full,Matrix.sum_apply]
  · have miss (k : Level K) : target .partialBatch n (k.val+1) ≠ n := by
      have hn : n.val < K := by have e := n.isLt; have ne : n.val ≠ K := fun hh => h (Fin.ext hh); omega
      intro he
      have eq := congrArg Fin.val he
      change min K (n.val+(k.val+1)) = n.val at eq
      omega
    simp [jump,miss,h]

omit [DecidableEq I] in
theorem whole_diagonal_row (n : Level K) :
    A.jump .wholeBatch n n =
      A.silent + ∑ k : Level K, if K-n.val < k.val+1 then A.batch k else 0 := by
  ext a b
  simp [jump,whole_rejected _ _ (Nat.zero_lt_succ _),Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  split <;> rfl

theorem earlier_block (p : Policy) (i n : Level K) (lt : i<n) :
    A.blockAt p S i n = A.jump p i n ⊗ₖ (1 : Matrix J J ℝ) := by
  ext ⟨a,j⟩ ⟨b,l⟩
  rw [blockAt,← A.combined_block p S]
  change A.jump p i n a b * (1:Matrix J J ℝ) j l + (1:Matrix (Level K×I) (Level K×I) ℝ) (i,a) (n,b) * _ = _
  simp [Matrix.one_apply,lt.ne]

end LeanQueueingTheory.Queue.BatchAdmission.Input

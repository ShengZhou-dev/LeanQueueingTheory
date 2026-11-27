import LeanQueueingTheory.Queue.VacationDeficit

/-! # Arrival potential blocks summed in equation (7.6.166) -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open Matrix BatchAdmission Stage
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ} (A : Input I K)

noncomputable def arrivalPotential : ℕ → Matrix I I ℝ
  | 0 => (-A.silent)⁻¹
  | n+1 => (-A.silent)⁻¹ * ∑ b : Level K, if b.val≤n then A.batch b * arrivalPotential (n-b.val) else 0
termination_by n => n

private theorem shifted_sum {V : Type*} [AddCommMonoid V] (f : ℕ → V) (d b : ℕ) :
    (∑ n ∈ Finset.range (d+1),if b≤n then f (n-b) else 0)=
      if b≤d then ∑ j ∈ Finset.range (d-b+1),f j else 0 := by
  by_cases h:b≤d
  · rw [if_pos h,show d+1=b+(d-b+1) by omega,Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s:=Finset.range b) (fun i hi => if_neg (Nat.not_le_of_lt (Finset.mem_range.mp hi))),zero_add]
    simp
  · rw [if_neg h]; apply Finset.sum_eq_zero; intro i hi; exact if_neg (by have := Finset.mem_range.mp hi; omega)

private theorem prefix_succ (d : ℕ) :
    prefixTime A (d+1)=(-A.silent)⁻¹ *ᵥ ((fun _ => (1:ℝ))+
      ∑ b : Level K,if b.val≤d then A.batch b *ᵥ prefixTime A (d-b.val) else 0) := by
  rw [prefixTime,deficitPotential.eq_2 A (d+1),deficitPotential.eq_2 A d,←mulVec_sub]
  congr 1
  rw [add_sub_add_comm,←Finset.sum_sub_distrib]
  congr 1
  · ext a; simp
  · apply Finset.sum_congr rfl; intro b _
    by_cases h:b.val≤d
    · rw [if_pos h,prefixTime,show d+1-b.val=d-b.val+1 by omega,mulVec_sub]
    · simp [h,show d+1-b.val=0 by omega,show d-b.val=0 by omega]

private theorem cumulative (d : ℕ) :
    (∑ n ∈ Finset.range (d+1+1),arrivalPotential A n *ᵥ (fun _ => (1:ℝ)))=
      (-A.silent)⁻¹ *ᵥ ((fun _ => (1:ℝ))+∑ b : Level K,if b.val≤d then A.batch b *ᵥ
        (∑ n ∈ Finset.range (d-b.val+1),arrivalPotential A n *ᵥ (fun _ => (1:ℝ))) else 0) := by
  rw [Finset.sum_range_succ',arrivalPotential.eq_1,add_comm,mulVec_add]; congr 1
  simp only [arrivalPotential.eq_2,←mulVec_mulVec,Matrix.sum_mulVec,apply_ite (fun M : Matrix I I ℝ => M *ᵥ (fun _ => (1:ℝ))),zero_mulVec,←Matrix.mulVec_sum]
  congr 1; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
  rw [shifted_sum (fun n => A.batch b *ᵥ (arrivalPotential A n *ᵥ (fun _ => (1:ℝ)))) d b.val]
  simp only [Matrix.mulVec_sum]

theorem prefix_blocks (d : ℕ) : prefixTime A d=∑ n ∈ Finset.range (d+1),arrivalPotential A n *ᵥ (fun _ => (1:ℝ)) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simp [prefixTime,deficitPotential,arrivalPotential]
    | succ d =>
      rw [prefix_succ,cumulative]
      congr 1; congr 1; apply Finset.sum_congr rfl; intro b _
      by_cases h:b.val≤d
      · simp only [if_pos h,ih (d-b.val) (by omega)]
      · simp [h]

end LeanQueueingTheory.Queue.VacationBoundary

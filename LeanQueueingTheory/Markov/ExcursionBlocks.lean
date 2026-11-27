import LeanQueueingTheory.Markov.MarkedExcursions
import LeanQueueingTheory.Markov.SubstochasticDecay

/-! # First marked exits with different phase spaces on the two boundaries -/
namespace LeanQueueingTheory.Markov.MarkedExcursions
open Matrix
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
abbrev KernelBlock (I J : Type*) := Matrix I J ℝ

/-- Stay in the starting layer for m silent clock ticks and then leave by
the selected mark. The end phase can belong to a different finite set. -/
noncomputable def first (P : KernelBlock I I) (U : KernelBlock I J) : KernelBlock I J :=
  fun i j => ∑' m : ℕ,(P^m * U) i j

omit [Fintype J] in
theorem first_series (P : KernelBlock I I) (U : KernelBlock I J)
    (h : Summable fun m : ℕ => P^m) (i : I) (j : J) :
    HasSum (fun m : ℕ => (P^m * U) i j) (((∑' m : ℕ,P^m)*U) i j) := by
  have a (k : I) := (Pi.hasSum.mp (Pi.hasSum.mp h.hasSum i) k).mul_right (U k j)
  exact hasSum_sum (s := Finset.univ) (fun k _ => a k)

omit [Fintype J] in
theorem first_eq (P : KernelBlock I I) (U : KernelBlock I J) (h : Summable fun m : ℕ => P^m) :
    first P U=(∑' m : ℕ,P^m)*U := by ext i j; exact (first_series P U h i j).tsum_eq

omit [Fintype J] in
theorem first_nonneg (P : KernelBlock I I) (U : KernelBlock I J) (hp : ∀ i j,0≤P i j)
    (hu : ∀ i j,0≤U i j) (i : I) (j : J) : 0≤ first P U i j :=
  tsum_nonneg fun n => Finset.sum_nonneg fun k _ => mul_nonneg (Substochastic.power_nonneg P hp n i k) (hu k j)

noncomputable def total (U : KernelBlock I J) : I → ℝ := U *ᵥ fun _ => 1

omit [Fintype I] [DecidableEq I] in
theorem total_apply (U : KernelBlock I J) (i : I) : total U i=∑ j,U i j := by simp [total,mulVec,dotProduct]

omit [Fintype I] [DecidableEq I] in
theorem total_mul (U : KernelBlock I J) (V : KernelBlock J K) : total (U*V)=U *ᵥ total V :=
  (Matrix.mulVec_mulVec _ _ _).symm

/-- Probability is conserved after summing the silent ticks before either
kind of exit. Different sets of target phases are permitted. -/
theorem first_total (P : KernelBlock I I) (U : KernelBlock I J) (V : KernelBlock I K)
    (h : Summable fun m : ℕ => P^m) (rows : total U+total V=(fun _ => 1)-total P) :
    total (first P U)+total (first P V)=fun _ => 1 := by
  rw [first_eq P U h,first_eq P V h,total_mul,total_mul,←mulVec_add,rows]
  have e : (fun _ : I => (1:ℝ))-total P=(1-P) *ᵥ (fun _ => 1) := by rw [sub_mulVec,one_mulVec]; rfl
  rw [e,mulVec_mulVec,h.tsum_pow_mul_one_sub,one_mulVec]

omit [Fintype J] in
/-- For a uniformized generator P=I+A/v, the first-exit matrix is
(-A)⁻¹B, also when B is rectangular. -/
theorem first_generator (A : KernelBlock I I) (B : KernelBlock I J) {v : ℝ} (hv : 0<v)
    (h : Summable fun m : ℕ => ((1 : KernelBlock I I)+v⁻¹ • A)^m) :
    first (1+v⁻¹ • A) (v⁻¹ • B)=(-A)⁻¹*B := by
  let P:=(1:KernelBlock I I)+v⁻¹ • A
  let F:=Queue.BatchAdmission.potential P v
  have eq : F*(-A)=1:=Queue.BatchAdmission.potential_eq A hv h
  have hu : IsUnit (-A):=IsUnit.of_mul_eq_one_right _ eq
  have inv:=congrArg (·*(-A)⁻¹) eq
  rw [mul_assoc,mul_nonsing_inv _ ((-A).isUnit_iff_isUnit_det.mp hu),mul_one,one_mul] at inv
  rw [first_eq _ _ h,←inv]
  simp only [F,Queue.BatchAdmission.potential,P,Matrix.mul_smul,Matrix.smul_mul]

end LeanQueueingTheory.Markov.MarkedExcursions

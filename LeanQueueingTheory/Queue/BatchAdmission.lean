import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # PH periods with finite-buffer batch admission (§7.6)

Positive batch sizes above K are lumped into the K+1 class. The phase
transition due to a rejected batch still occurs. The resolvent is computed
from uniformized transient visits, before taking the level blocks.
-/
namespace LeanQueueingTheory.Queue.BatchAdmission
open Matrix
open scoped Kronecker

inductive Policy | partialBatch | wholeBatch
  deriving DecidableEq

def target (p : Policy) {K : ℕ} (i : Fin (K+1)) (b : ℕ) : Fin (K+1) :=
  match p with
  | .partialBatch => ⟨min K (i.val+b),by omega⟩
  | .wholeBatch => if h : i.val+b ≤ K then ⟨i.val+b,by omega⟩ else i

theorem target_ge (p : Policy) {K : ℕ} (i : Fin (K+1)) (b : ℕ) : i ≤ target p i b := by
  cases p
  · change i.val ≤ min K (i.val+b); omega
  · simp only [target]; split
    · change i.val ≤ i.val+b; omega
    · rfl

/-- In a full-buffer transition, partial admission collects the entire tail. -/
theorem partial_full {K : ℕ} (i : Fin (K+1)) (b : ℕ) :
    target .partialBatch i b = Fin.last K ↔ K-i.val ≤ b := by
  rw [Fin.ext_iff]; change min K (i.val+b) = K ↔ _
  rw [min_eq_left_iff]; omega

/-- A positive batch gives a same-level transition under whole admission
exactly when it exceeds the available space. Its phase mark is retained. -/
theorem whole_rejected {K : ℕ} (i : Fin (K+1)) (b : ℕ) (hb : 0 < b) :
    target .wholeBatch i b = i ↔ K-i.val < b := by
  simp only [target]; split
  · rw [Fin.ext_iff]; change i.val+b = i.val ↔ _; omega
  · simp only [eq_self, true_iff]; omega

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {K : ℕ}
abbrev Level (K : ℕ) := Fin (K+1)
abbrev Block (I J : Type*) := Matrix (I × J) (I × J) ℝ

/-- The positive-batch matrices D are indexed by size minus one; the last
index includes the whole tail above capacity. D0 also contains silent phase
transitions. T is the service subgenerator. -/
noncomputable def generator (p : Policy) (D0 : Matrix I I ℝ) (D : Level K → Matrix I I ℝ)
    (T : Matrix J J ℝ) : Matrix (Level K) (Level K) (Block I J) := fun i n =>
  (if i = n then (D0 ⊗ₖ (1 : Matrix J J ℝ)) + ((1 : Matrix I I ℝ) ⊗ₖ T) else 0) +
    ∑ b, if target p i (b.val+1) = n then D b ⊗ₖ (1 : Matrix J J ℝ) else 0

theorem lower_zero (p : Policy) (D0 : Matrix I I ℝ) (D : Level K → Matrix I I ℝ)
    (T : Matrix J J ℝ) (i n : Level K) (h : n < i) : generator p D0 D T i n = 0 := by
  have ht (b : Level K) : target p i (b.val+1) ≠ n := ne_of_gt (lt_of_lt_of_le h (target_ge ..))
  simp [generator,h.ne',ht]

/-- The diagonal includes precisely the rejected batches for WBAS. -/
theorem whole_diagonal (D0 : Matrix I I ℝ) (D : Level K → Matrix I I ℝ)
    (T : Matrix J J ℝ) (i : Level K) :
    generator .wholeBatch D0 D T i i =
    (D0 ⊗ₖ (1 : Matrix J J ℝ)) + ((1 : Matrix I I ℝ) ⊗ₖ T) +
      ∑ b, if K-i.val < b.val+1 then D b ⊗ₖ (1 : Matrix J J ℝ) else 0 := by
  simp [generator,whole_rejected _ _ (Nat.zero_lt_succ _)]

/-- Expected visits times the mean length of a uniformization step. -/
noncomputable def potential {L B : Type*} [Fintype L] [DecidableEq L]
    [NormedRing B] [NormedAlgebra ℝ B] (P : Matrix L L B) (v : ℝ) : Matrix L L B :=
  v⁻¹ • ∑' m : ℕ, P^m

/-- Summing transient visit probabilities gives the potential equation. Its
transience hypothesis is summability of the powers of the killed step kernel. -/
theorem potential_eq {L B : Type*} [Fintype L] [DecidableEq L] [NormedRing B] [NormedAlgebra ℝ B]
    (Q : Matrix L L B) {v : ℝ} (_hv : 0 < v)
    (h : Summable (fun m : ℕ => ((1 : Matrix L L B) + v⁻¹ • Q)^m)) :
    potential (1 + v⁻¹ • Q) v * (-Q) = 1 := by
  let P := (1 : Matrix L L B) + v⁻¹ • Q
  have e : (1 : Matrix L L B)-P = v⁻¹ • (-Q) := by dsimp [P]; simp
  have hh := h.tsum_pow_mul_one_sub
  change (∑' m : ℕ, P^m) * (1-P) = 1 at hh
  rw [e,Matrix.mul_smul] at hh
  simpa only [potential,Matrix.smul_mul] using hh

/-- First-step exit probabilities are summed over every possible number of
transient steps. In continuous time the killing rate is divided by the clock
rate in a single step. -/
theorem exit_series {L B : Type*} [Fintype L] [DecidableEq L] [NormedRing B] [NormedAlgebra ℝ B]
    (P E : Matrix L L B) (v : ℝ) (h : Summable (fun m : ℕ => P^m)) :
    (∑' m : ℕ, P^m * (v⁻¹ • E)) = potential P v * E := by
  rw [h.tsum_mul_right,Matrix.mul_smul,potential,Matrix.smul_mul]

/-- Recover one level block using only lower levels and the inverse of its
own diagonal subgenerator. H supplies the initial phases at level zero. -/
theorem level_recursion {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (Q : Matrix (Level K) (Level K) B) (v : ℝ) (hv : 0 < v)
    (h : Summable (fun m : ℕ => ((1 : Matrix (Level K) (Level K) B)+v⁻¹ • Q)^m))
    (upper : ∀ i n, n < i → Q i n = 0)
    (H : B) (n : Level K) (rightInv : B) (inv_eq : (-Q n n)*rightInv = 1) :
    let A := fun i => H * potential (1 + v⁻¹ • Q) v 0 i
    A n = ((if n=0 then H else 0) + ∑ i ∈ Finset.Iio n, A i * Q i n) * rightInv := by
  let W := potential (1 + v⁻¹ • Q) v
  let A := fun i => H * W 0 i
  have eq := congrArg (fun U : Matrix (Level K) (Level K) B => H * U 0 n) (potential_eq Q hv h)
  change H * ((W * (-Q)) 0 n) = _ at eq
  simp only [Matrix.mul_apply,Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib] at eq
  have s : (∑ i, A i * Q i n) = (∑ i ∈ Finset.Iio n, A i * Q i n) + A n * Q n n := by
    rw [add_comm (∑ i ∈ Finset.Iio n, A i * Q i n) (A n * Q n n),←Finset.sum_insert (s := Finset.Iio n) (a := n) (f := fun i => A i * Q i n) (by simp)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hn : n < i := by simp at hi; omega
    simp [upper _ _ hn]
  have eq' : -(∑ i, A i * Q i n) = if n=0 then H else 0 := by
    simpa [A,Finset.mul_sum,mul_assoc,Matrix.one_apply,eq_comm,mul_ite] using eq
  rw [s] at eq'
  have t : A n * (-Q n n) = (if n=0 then H else 0) + ∑ i ∈ Finset.Iio n, A i * Q i n := by
    rw [mul_neg,←eq']; abel
  change A n = _
  rw [←t,mul_assoc,inv_eq,mul_one]

end LeanQueueingTheory.Queue.BatchAdmission

import LeanQueueingTheory.Queue.BatchAdmission
import LeanQueueingTheory.Markov.PhaseRenewal

/-! # Marked excursions of a uniformized phase process

Before each marked jump there may be any number of within-phase steps.
Stopping on D and counting the B jumps gives both the QBD down-embedding
and the count of PH renewals before an independent PH deadline.
-/
namespace LeanQueueingTheory.Markov.MarkedExcursions
open Matrix Queue.BatchAdmission
open scoped Kronecker Matrix.Norms.Operator
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Sum the disjoint path weights, keeping terminal phase labels. -/
noncomputable def paths (P B D : Matrix I I ℝ) (v : ℝ) : ℕ → Matrix I I ℝ
  | 0 => ∑' m : ℕ, P^m * (v⁻¹ • D)
  | k+1 => ∑' m : ℕ, (P^m * (v⁻¹ • B)) * paths P B D v k

theorem marked_count (P B D : Matrix I I ℝ) (v : ℝ) (summable : Summable fun m : ℕ => P^m) (k : ℕ) :
    paths P B D v k = (potential P v * B)^k * (potential P v * D) := by
  induction k with
  | zero => simpa [paths] using exit_series P D v summable
  | succ k ih =>
    rw [paths,(summable.mul_right _).tsum_mul_right,exit_series P B v summable,ih,pow_succ']
    simp only [mul_assoc]

/-- For an interior QBD level use the up block as B and the down block as
D. The boundary changes the law of the very first up or down passage. -/
theorem departure_kernel (A B D : Matrix I I ℝ) {v : ℝ} (hv : 0 < v)
    (h : Summable fun m : ℕ => ((1 : Matrix I I ℝ) + v⁻¹ • A)^m)
    (U : Matrix I I ℝ) (inv : (-A)*U = 1) (k : ℕ) :
    paths (1 + v⁻¹ • A) B D v k = (U*B)^k*(U*D) := by
  have e := congrArg (· * U) (potential_eq A hv h)
  rw [mul_assoc,inv,mul_one,one_mul] at e
  rw [marked_count _ _ _ _ h,e]

/-- An invisible renewal-free stretch evolves under the Kronecker sum.
A renewal restarts the first clock and a deadline exit kills the second. -/
theorem renewal_before_deadline (R : PhaseType.Representation I) (S : PhaseType.Representation J)
    {v : ℝ} (hv : 0 < v)
    (U : Matrix (I × J) (I × J) ℝ)
    (k : ℕ) :
    let G := R.generator ⊗ₖ (1 : Matrix J J ℝ) + (1 : Matrix I I ℝ) ⊗ₖ S.generator
    let B := R.restart ⊗ₖ (1 : Matrix J J ℝ)
    let D := (1 : Matrix I I ℝ) ⊗ₖ Matrix.diagonal S.exitRate
    Summable (fun m : ℕ => ((1 : Matrix (I × J) (I × J) ℝ) + v⁻¹ • G)^m) →
    (-G)*U = 1 →
    paths (1+v⁻¹ • G) B D v k = (U*B)^k*(U*D) := by
  intro G B D h inv
  exact departure_kernel G B D hv h U inv k

end LeanQueueingTheory.Markov.MarkedExcursions

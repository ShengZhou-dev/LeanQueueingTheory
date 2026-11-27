import LeanQueueingTheory.Markov.QuasiBirthDeath
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Occupation of a homogeneous half-strip before the first exit below it -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.Green
open Matrix
open scoped ENNReal
abbrev Mat (I J : Type*) := Matrix I J ℝ≥0∞
scoped instance {X Y : Type*} : PartialOrder (Mat X Y) := inferInstanceAs (PartialOrder (X → Y → ℝ≥0∞))
abbrev Layers (J I : Type*) := ℕ → Mat J I
variable {I J Z : Type*} [Fintype I] [DecidableEq I]
variable (B S D : Mat I I)

def inject (C : Mat J I) : Layers J I
  | 0 => C
  | _+1 => 0

noncomputable def receive (x : Layers J I) : Layers J I
  | 0 => x 0*S+x 1*D
  | n+1 => x n*B+x (n+1)*S+x (n+2)*D

noncomputable def visits (C : Mat J I) : ℕ → Layers J I
  | 0 => inject C
  | n+1 => receive B S D (visits C n)

noncomputable def potential (C : Mat J I) (k : ℕ) : Mat J I := fun i j => ∑' n,visits B S D C n k i j

omit [DecidableEq I] in
theorem series_mul (f : ℕ → Mat J I) (A : Mat I Z) (i : J) (j : Z) :
    (∑' n,(f n*A) i j)=((Matrix.of fun u v => ∑' n,f n u v)*A) i j := by
  simp only [Matrix.mul_apply,Matrix.of_apply,←ENNReal.tsum_mul_right]
  exact Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)

omit [DecidableEq I] in
theorem balance (C : Mat J I) (n : ℕ) : potential B S D C n=inject C n+receive B S D (potential B S D C) n := by
  ext i j; rw [potential,tsum_eq_zero_add' ENNReal.summable]
  cases n with
  | zero => simp only [visits,inject,receive,Matrix.add_apply,ENNReal.tsum_add,series_mul]; rfl
  | succ n => simp only [visits,inject,receive,Matrix.add_apply,ENNReal.tsum_add,series_mul]; rfl

omit [DecidableEq I] in
theorem receive_mono {x y : Layers J I} (h : x≤y) : receive B S D x≤receive B S D y := by
  have mult (n : ℕ) (A : Mat I I) : x n*A≤y n*A := by
    intro i j; exact Finset.sum_le_sum fun l _ => mul_le_mul_left (h n i l) _
  intro n i j
  cases n with
  | zero => exact add_le_add (mult 0 S i j) (mult 1 D i j)
  | succ n => exact add_le_add (add_le_add (mult n B i j) (mult _ S i j)) (mult _ D i j)

omit [DecidableEq I] in
theorem least (C : Mat J I) (x : Layers J I) (upper : ∀ n,inject C n+receive B S D x n≤x n) :
    potential B S D C≤x := by
  let part (m : ℕ) : Layers J I:=fun n => ∑ k ∈ Finset.range m,visits B S D C k n
  have shift (m n : ℕ) : part (m+1) n=inject C n+receive B S D (part m) n := by
    change (∑ k ∈ Finset.range (m+1),visits B S D C k n)=_
    rw [Finset.sum_range_succ']
    rw [add_comm]; congr 1
    cases n with
    | zero => simp only [visits,receive,part,Matrix.sum_mul,Finset.sum_add_distrib]
    | succ n => simp only [visits,receive,part,Matrix.sum_mul,Finset.sum_add_distrib]
  have le (m : ℕ) : part m≤x := by
    induction m with
    | zero => intro n i j; simp [part]
    | succ m ih =>
      intro n i j; rw [shift]; exact (add_le_add_right (receive_mono B S D ih n i j) _).trans (upper n i j)
  intro n i j
  apply ENNReal.tsum_le_of_sum_range_le; intro m
  simpa only [part,Matrix.sum_apply] using le m n i j

variable [Fintype J]
omit [DecidableEq I] in
theorem linear (C : Mat Z J) (A : Mat J I) (n : ℕ) :
    potential B S D (C*A) n=C*potential B S D A n := by
  have eq (k n : ℕ) : visits B S D (C*A) k n=C*visits B S D A k n := by
    induction k generalizing n with
    | zero => cases n <;> simp [visits,inject,Matrix.mul_zero]
    | succ k ih => cases n <;> simp only [visits,receive,ih,Matrix.mul_add,Matrix.mul_assoc]
  ext i j
  simp only [potential,eq,Matrix.mul_apply,←ENNReal.tsum_mul_left]
  exact Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)

end LeanQueueingTheory.Markov.QuasiBirthDeath.Green

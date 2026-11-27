import LeanQueueingTheory.Markov.PhaseConvolution
import LeanQueueingTheory.Queue.RandomServiceCycles

/-! # Random sums driven by a discrete phase chain

At a service absorption, advance the counting phase once. A live counting
phase restarts service with its initial distribution. The same operator
gives the continuous generator and the discrete kernel when the individual
duration has no initial atom at zero.
-/
namespace LeanQueueingTheory.Markov.PhaseType.RandomSum
open MeasureTheory Matrix Real
open scoped NNReal
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

noncomputable def block (T : Matrix I I ℝ) (e a : I → ℝ) (S : Matrix J J ℝ) :
    Matrix (I × J) (I × J) ℝ := fun p q =>
  (if q.2=p.2 then T p.1 q.1 else 0) + e p.1 * a q.1 * S p.2 q.2

omit [DecidableEq I] in
theorem product_action (T : Matrix I I ℝ) (e a x : I → ℝ) (S : Matrix J J ℝ) (y : J → ℝ) (i : I) (j : J) :
    (∑ q : I × J, block T e a S (i,j) q * (x q.1 * y q.2)) =
      (∑ k, T i k * x k) * y j + e i * (∑ k, a k * x k) * ∑ l, S j l * y l := by
  classical
  simp only [Fintype.sum_prod_type,block,add_mul,Finset.sum_add_distrib]
  congr 1
  · simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_mul,mul_assoc]
  · simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

/-- Transfer equation for the Kronecker generator (7.1.43). -/
theorem continuous_transfer (R : Representation I) (S : Matrix J J ℝ) (d : J → ℝ)
    {t : ℝ} {x : I → ℝ} {y : J → ℝ} (hx : R.Resolves t x)
    (hy : ∀ j, y j = d j + R.transferValue x * ∑ l, S j l*y l) (i : I) (j : J) :
    t * (x i * y j) - (∑ q : I × J,
      block R.generator R.exitRate (fun k => R.initial k) S (i,j) q * (x q.1 * y q.2)) =
      R.exitRate i * d j := by
  rw [product_action]
  change _ - (_ + R.exitRate i * R.transferValue x * _) = _
  linear_combination y j * hx i + R.exitRate i * hy j

omit [DecidableEq I] in
/-- Counting each discrete service transition contributes one factor z.
This proves the transfer equation for (7.1.50) with no zero-step atom. -/
theorem discrete_transfer (T : Matrix I I ℝ) (e a x : I → ℝ) (S : Matrix J J ℝ) (d y : J → ℝ)
    (z : ℝ) (hx : ∀ i, x i = z*(e i + ∑ k, T i k*x k))
    (hy : ∀ j, y j = d j + (∑ k, a k*x k)*(∑ l, S j l*y l)) (i : I) (j : J) :
    x i*y j = z*(e i*d j + ∑ q : I × J, block T e a S (i,j) q*(x q.1*y q.2)) := by
  rw [product_action]
  linear_combination y j * hx i + z * e i * hy j

/-- Integration over the actual independent component lifetimes and then
over their count gives the count PGF evaluated at the lifetime transform. -/
theorem transform (D : Measure ℝ≥0) [IsProbabilityMeasure D] (count : Measure ℕ) (s : ℝ) :
    (∫ n, ∫ x : Fin n → ℝ≥0, exp (-s*∑ i, (x i : ℝ)) ∂Measure.pi (fun _ => D) ∂count) =
      ∫ n, (∫ x : ℝ≥0, exp (-s*x) ∂D)^n ∂count := by
  simp_rw [Queue.RandomServiceCycles.subtree_sum]

end LeanQueueingTheory.Markov.PhaseType.RandomSum

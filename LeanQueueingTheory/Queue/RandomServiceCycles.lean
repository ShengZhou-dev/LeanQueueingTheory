import LeanQueueingTheory.Probability.MixedPoisson
import Mathlib.MeasureTheory.Integral.Pi

/-! # Transforms of service cycles and renewal gaps (§6.3, §6.4, §6.7)

During one service the number of new busy subtrees is mixed Poisson. The
same random-count transform, now counting potential service completions,
controls the homogeneous GI/M/s tail. A single vacation ending empty
starts the next busy period with the following arrival.
-/
namespace LeanQueueingTheory.Queue.RandomServiceCycles
open MeasureTheory ProbabilityTheory Probability.Randomization Set Real
open scoped NNReal

/-- The busy period started by n customers consists of n independent busy
subtrees in the branching representation. -/
theorem subtree_sum (D : Measure ℝ≥0) [IsProbabilityMeasure D] (s : ℝ) (n : ℕ) :
    (∫ x : Fin n → ℝ≥0, exp (-s * ∑ i, (x i : ℝ)) ∂Measure.pi (fun _ => D)) =
      (∫ x : ℝ≥0, exp (-s*x) ∂D)^n := by
  simp_rw [Finset.mul_sum,Real.exp_sum]
  simpa using integral_fintype_prod_eq_prod (μ := fun _ : Fin n => D)
    (fun _ (x : ℝ≥0) => exp (-s*x))

/-- Laplace transform of a first service and of all busy periods spawned
by arrivals during it, using the duration-dependent Poisson law. -/
theorem busy_transform (B D : Measure ℝ≥0) [IsProbabilityMeasure D] (r : ℝ≥0) (s : ℝ) :
    (∫ b, ∫ n, ∫ x : Fin n → ℝ≥0, exp (-s*((b : ℝ)+∑ i, (x i : ℝ)))
      ∂Measure.pi (fun _ => D) ∂poissonMeasure (r*b) ∂B) =
      ∫ b : ℝ≥0, exp (-(s+r-r*(∫ x : ℝ≥0, exp (-s*x) ∂D))*b) ∂B := by
  simp_rw [mul_add, Real.exp_add, integral_const_mul, subtree_sum, poisson_pgf]
  apply integral_congr_ae
  apply ae_of_all
  intro b
  dsimp only
  rw [←Real.exp_add,NNReal.coe_mul]
  congr 1
  ring

/-- The geometric candidate solves the homogeneous population balance
precisely at the renewal-transform fixed point (6.4.18). -/
theorem geometric_bulk (A : Measure ℝ≥0) [IsProbabilityMeasure A] (g : ℝ≥0) (k : ℕ) {z : ℝ}
    (hz : z ∈ Ioo 0 1) :
    (∫ n, z^(k+n) ∂(arrivals g ∘ₘ A)) = z^(k+1) ↔
      (∫ x : ℝ≥0, exp (-(g:ℝ)*(1-z)*x) ∂A) = z := by
  simp_rw [pow_add,integral_const_mul]
  rw [service_pgf A g ⟨hz.1.le,hz.2.le⟩,pow_one]
  exact mul_right_inj' (pow_ne_zero _ hz.1.ne')

/-- In the exponential-gap case the unique root strictly below one is
the offered load divided by the aggregate service rate. -/
theorem exponential_gap_root {a g z : ℝ} (ha : 0 < a) (hg : 0 < g) (hz : z < 1) :
    z = a/(a+g*(1-z)) ↔ z = a/g := by
  rw [eq_div_iff (by positivity : a+g*(1-z) ≠ 0),eq_div_iff hg.ne']
  constructor
  · intro h
    have e : (1-z)*(z*g-a) = 0 := by linarith only [show (1-z)*(z*g-a) = z*(a+g*(1-z))-a by ring,h]
    linarith [(mul_eq_zero.mp e).resolve_left (sub_pos.mpr hz).ne']
  · intro h
    linear_combination (1-z)*h

/-- Under a single vacation policy the initial number is max(1,N(V)).
This recovers (6.7.29) for an arbitrary independent vacation law. -/
theorem single_vacation (V : Measure ℝ≥0) [IsProbabilityMeasure V] (r : ℝ≥0) {z : ℝ} (hz : z ∈ Icc 0 1) :
    (∫ n : ℕ, z^(max 1 n) ∂(arrivals r ∘ₘ V)) =
      (∫ v : ℝ≥0, exp (-(r:ℝ)*(1-z)*v) ∂V) - (arrivals r ∘ₘ V).real {0}*(1-z) := by
  let P := arrivals r ∘ₘ V
  have h (n : ℕ) : z^(max 1 n) = z^n - ({0}:Set ℕ).indicator (fun _ => 1-z) n := by
    cases n <;> simp [Set.indicator]
  have hi : Integrable (fun n : ℕ => z^n) P := Integrable.of_bound
    Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun n => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz.1 _)]
      exact pow_le_one₀ hz.1 hz.2)
  simp_rw [h]
  rw [integral_sub hi ((integrable_const _).indicator (measurableSet_singleton _)),
    integral_indicator_const _ (measurableSet_singleton _), service_pgf V r hz]
  rfl

end LeanQueueingTheory.Queue.RandomServiceCycles

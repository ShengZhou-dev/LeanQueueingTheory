import LeanQueueingTheory.Probability.MixedPoisson
import Mathlib.MeasureTheory.Integral.Pi

/-! # Independent sums on the finite product selected by a random count -/
namespace LeanQueueingTheory.Probability.RandomCountSum
open MeasureTheory ProbabilityTheory Set
variable {M : Type*} [MeasurableSpace M] [AddCommMonoid M] [MeasurableAdd₂ M]

noncomputable def sums (μ : Measure M) : Kernel ℕ M where
  toFun n := (Measure.pi (fun _ : Fin n => μ)).map (fun x => ∑ i, x i)
  measurable' := measurable_of_countable _

instance (μ : Measure M) [IsProbabilityMeasure μ] : IsMarkovKernel (sums μ) where
  isProbabilityMeasure n := Measure.isProbabilityMeasure_map (by
    exact (show Measurable (fun x : Fin n → M => ∑ i, x i) by fun_prop).aemeasurable)

theorem transform (μ : Measure M) [IsProbabilityMeasure μ] (count : Measure ℕ) [IsProbabilityMeasure count]
    (f : M → ℝ) (hf : Measurable f) (hf0 : f 0 = 1) (hadd : ∀ x y, f (x+y) = f x * f y)
    (hi : Integrable f (sums μ ∘ₘ count)) :
    (∫ t, f t ∂(sums μ ∘ₘ count)) = ∫ n, (∫ t, f t ∂μ)^n ∂count := by
  rw [Randomization.expectation _ _ hi]
  apply integral_congr_ae
  apply ae_of_all
  intro n
  change (∫ x, f x ∂(Measure.pi (fun _ : Fin n => μ)).map (fun x => ∑ i, x i)) = _
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable]
  have eq (x : Fin n → M) (s : Finset (Fin n)) : f (∑ i ∈ s, x i) = ∏ i ∈ s, f (x i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hf0
    | insert i s hs ih => rw [Finset.sum_insert hs,Finset.prod_insert hs,hadd,ih]
  simp_rw [eq]
  simpa using integral_fintype_prod_eq_prod (μ := fun _ : Fin n => μ) (fun _ x => f x)

theorem count_pgf (μ count : Measure ℕ) [IsProbabilityMeasure μ] [IsProbabilityMeasure count]
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    (∫ k, z^k ∂(sums μ ∘ₘ count)) = ∫ n, (∫ k, z^k ∂μ)^n ∂count := by
  apply transform _ _ (fun n : ℕ => z^n) (measurable_of_countable _) (pow_zero _) (pow_add z)
  exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ fun n => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz.1 n)]
    exact pow_le_one₀ hz.1 hz.2)

end LeanQueueingTheory.Probability.RandomCountSum

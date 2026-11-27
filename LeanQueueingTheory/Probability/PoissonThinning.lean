import LeanQueueingTheory.Probability.Poisson
import Mathlib.Probability.Distributions.Binomial
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Independent Bernoulli marking of Poisson counts -/
namespace LeanQueueingTheory.Probability.Poisson
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
variable (r : ℝ≥0) (p : unitInterval)

def keptRate : ℝ≥0 := ⟨r * (p : ℝ), mul_nonneg r.2 p.2.1⟩
def discardedRate : ℝ≥0 := ⟨r * (1 - (p : ℝ)), mul_nonneg r.2 (sub_nonneg.mpr p.2.2)⟩

/-- Select each of n events independently with probability p. -/
noncomputable def splitGiven (n : ℕ) : Measure (ℕ × ℕ) :=
  (binomial n p).map (fun a => (a, n - a))

theorem splitGiven_singleton (n a b : ℕ) :
    splitGiven p n {(a,b)} = if n = a+b then binomial n p {a} else 0 := by
  rw [splitGiven, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  by_cases h : n-a = b
  · have he : (fun j : ℕ => (j,n-j)) ⁻¹' {(a,b)} = {a} := by ext j; simp_all
    rw [he]
    split_ifs with hn
    · rfl
    · have hlt : n < a := by omega
      simp [binomial_singleton, Nat.choose_eq_zero_of_lt hlt]
  · have he : (fun j : ℕ => (j,n-j)) ⁻¹' {(a,b)} = ∅ := by ext j; simp_all
    rw [he, measure_empty, if_neg (by omega)]

/-- Joint law of the selected count and its complement. -/
noncomputable def splitLaw : Measure (ℕ × ℕ) :=
  (poissonMeasure r).bind (splitGiven p)

theorem poisson_binomial_split_mass (a b : ℕ) :
    binomial (a+b) p {a} * poissonMeasure r {a+b} =
      poissonMeasure (keptRate r p) {a} * poissonMeasure (discardedRate r p) {b} := by
  rw [binomial_singleton, poissonMeasure_singleton, poissonMeasure_singleton, poissonMeasure_singleton]
  rw [← ENNReal.ofReal_mul (binomial_nonneg (p := p)), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hf : ((a+b).choose a : ℝ) * a.factorial * b.factorial = (a+b).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    simp only [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have he : Real.exp (-(r : ℝ)) =
      Real.exp (-((r : ℝ) * p)) * Real.exp (-((r : ℝ) * (1-p))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change _ = (Real.exp (-((r : ℝ) * p)) * ((r : ℝ) * p)^a / a.factorial) *
    (Real.exp (-((r : ℝ) * (1-p))) * ((r : ℝ) * (1-p))^b / b.factorial)
  simp only [Nat.add_sub_cancel_left, he, pow_add, mul_pow]
  have hcomb : ((a+b).choose a : ℝ) / (a+b).factorial = 1 / ((a.factorial : ℝ) * b.factorial) := by
    field_simp
    linarith
  linear_combination (norm := ring_nf)
    (p : ℝ)^a * (1-(p : ℝ))^b * Real.exp (-((r : ℝ)*p)) *
    Real.exp (-((r : ℝ)*(1-p))) * (r : ℝ)^a * (r : ℝ)^b * hcomb

theorem splitLaw_eq_prod : splitLaw r p =
    (poissonMeasure (keptRate r p)).prod (poissonMeasure (discardedRate r p)) := by
  apply Measure.ext_of_singleton
  rintro ⟨a,b⟩
  rw [splitLaw, Measure.bind_apply (measurableSet_singleton _) (measurable_of_countable _).aemeasurable,
    lintegral_countable', tsum_eq_single (a+b)]
  · rw [splitGiven_singleton, if_pos rfl, ← singleton_prod_singleton, Measure.prod_prod,
      poisson_binomial_split_mass]
  · intro n hn
    rw [splitGiven_singleton, if_neg hn, zero_mul]

end LeanQueueingTheory.Probability.Poisson

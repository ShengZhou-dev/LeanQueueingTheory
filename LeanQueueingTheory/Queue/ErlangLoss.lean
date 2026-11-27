import LeanQueueingTheory.Probability.Poisson
import LeanQueueingTheory.Markov.BirthDeath
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Real

/-! # Erlang loss (M/M/s/s)
The normalized balance law is the offered Poisson law conditioned on at most
s occupied servers. The full-state probability satisfies Erlang's recursion.
-/
namespace LeanQueueingTheory.Queue.ErlangLoss
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open LeanQueueingTheory.Probability

noncomputable def weight (a : ℝ≥0) (n : ℕ) : ℝ := (a : ℝ)^n/n.factorial
noncomputable def normalizer (a : ℝ≥0) (s : ℕ) := ∑ n ∈ Finset.range (s+1), weight a n
noncomputable def blocking (a : ℝ≥0) (s : ℕ) := weight a s / normalizer a s

theorem weight_nonneg (a : ℝ≥0) (n : ℕ) : 0 ≤ weight a n := by unfold weight; positivity

theorem normalizer_pos (a : ℝ≥0) (s : ℕ) : 0 < normalizer a s := by
  have h := Finset.single_le_sum (f := weight a) (fun i _ => weight_nonneg a i)
    (Finset.mem_range.mpr (Nat.zero_lt_succ s))
  exact lt_of_lt_of_le (by simp [weight] : 0 < weight a 0) h

theorem weight_step (a : ℝ≥0) (n : ℕ) :
    weight a (n+1) * (n+1 : ℝ) = weight a n * a := by
  unfold weight
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp [hn]

noncomputable def law (a : ℝ≥0) (s : ℕ) := cond (poissonMeasure a) (Iic s)

theorem poisson_truncation (a : ℝ≥0) (s : ℕ) :
    (poissonMeasure a).real (Iic s) = Real.exp (-(a : ℝ)) * normalizer a s := by
  have he : Iic s = (Finset.range (s+1) : Set ℕ) := by ext n; simp
  rw [he, ← sum_measureReal_singleton, normalizer, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [poissonMeasure_real_singleton]
  unfold weight
  ring

theorem truncation_ne_zero (a : ℝ≥0) (s : ℕ) : poissonMeasure a (Iic s) ≠ 0 := by
  have h := (poisson_truncation a s).symm ▸ mul_pos (Real.exp_pos (-(a : ℝ))) (normalizer_pos a s)
  exact (ENNReal.toReal_ne_zero.mp h.ne').1

instance (a : ℝ≥0) (s : ℕ) : IsProbabilityMeasure (law a s) :=
  cond_isProbabilityMeasure (truncation_ne_zero a s)

theorem mass (a : ℝ≥0) (s n : ℕ) : (law a s).real {n} =
    if n ≤ s then weight a n / normalizer a s else 0 := by
  rw [law, measureReal_def, cond_apply measurableSet_Iic, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change ((poissonMeasure a).real (Iic s))⁻¹ * (poissonMeasure a).real (Iic s ∩ {n}) = _
  rw [poisson_truncation]
  by_cases h : n ≤ s
  · rw [inter_eq_right.mpr (show ({n} : Set ℕ) ⊆ Iic s from singleton_subset_iff.mpr h), poissonMeasure_real_singleton, if_pos h]
    unfold weight
    field_simp [(Real.exp_pos _).ne', (normalizer_pos a s).ne']
  · have he : Iic s ∩ {n} = ∅ := by ext x; simp; grind
    simp [h, he]

theorem full_probability (a : ℝ≥0) (s : ℕ) : (law a s).real {s} = blocking a s := by
  simp [mass, blocking]

theorem detailed_balance (a : ℝ≥0) (s : ℕ) (μ : ℝ) :
    BirthDeath.DetailedBalance (fun n => if n < s then a*μ else 0)
      (fun n => n*μ) (fun n => (law a s).real {n}) := by
  intro n
  simp only [mass, Nat.cast_succ]
  by_cases h : n < s
  · rw [if_pos h, if_pos h.le, if_pos (show n+1 ≤ s by omega)]
    have hw := weight_step a n
    field_simp [(normalizer_pos a s).ne']
    linear_combination -μ*hw
  · simp [h, show ¬n+1 ≤ s by omega]

@[simp] theorem blocking_zero_servers (a : ℝ≥0) : blocking a 0 = 1 := by
  simp [blocking, normalizer, weight]

theorem blocking_succ (a : ℝ≥0) (s : ℕ) :
    blocking a (s+1) = a * blocking a s / (s+1 + a*blocking a s) := by
  have hw := weight_step a s
  have hz := (normalizer_pos a s).ne'
  have hnext := (normalizer_pos a (s+1)).ne'
  have hstep : normalizer a (s+1) = normalizer a s + weight a (s+1) := Finset.sum_range_succ ..
  have hb : 0 ≤ blocking a s := div_nonneg (weight_nonneg _ _) (normalizer_pos _ _).le
  have hp : 0 < (s : ℝ)+1 + a*blocking a s := by positivity
  apply (eq_div_iff hp.ne').mpr
  unfold blocking
  rw [hstep] at hnext ⊢
  field_simp [hz, hnext]
  linear_combination (normalizer a s)*hw

/-- At one server, the loads zero and two contradict the claimed load convexity
on printed page 83 by the midpoint inequality. -/
theorem one_server_midpoint : (blocking 0 1 + blocking 2 1) / 2 < blocking 1 1 := by
  norm_num [blocking_succ, blocking_zero_servers]

end LeanQueueingTheory.Queue.ErlangLoss

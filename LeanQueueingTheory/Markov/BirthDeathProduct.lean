import LeanQueueingTheory.Markov.BirthDeath
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Product-form criterion for a normalized birth–death balance law -/
namespace LeanQueueingTheory.BirthDeath
open MeasureTheory
open scoped ENNReal

structure Rates where
  birth : ℕ → ℝ
  death : ℕ → ℝ
  birth_nonneg : ∀ n, 0 ≤ birth n
  death_pos : ∀ n, 0 < death (n+1)

namespace Rates
variable (r : Rates)
noncomputable def weight (n : ℕ) := ∏ i ∈ Finset.range n, r.birth i / r.death (i+1)

theorem weight_nonneg (n : ℕ) : 0 ≤ r.weight n := Finset.prod_nonneg (fun i _ =>
  div_nonneg (r.birth_nonneg i) (r.death_pos i).le)

theorem weight_balance : DetailedBalance r.birth r.death r.weight := by
  intro n
  rw [weight, weight, Finset.prod_range_succ, mul_assoc, div_mul_cancel₀ _ (r.death_pos n).ne']

theorem eq_weight_mul {p : ℕ → ℝ} (hp : GlobalBalance r.birth r.death p) (n : ℕ) :
    p n = p 0 * r.weight n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    apply mul_right_cancel₀ (r.death_pos n).ne'
    rw [mul_assoc, ← r.weight_balance n, ← mul_assoc, ← ih, hp.detailedBalance n]

noncomputable def mass (n : ℕ) := r.weight n / ∑' j, r.weight j

theorem normalizer_pos (h : Summable r.weight) : 0 < ∑' n, r.weight n := by
  exact lt_of_lt_of_le (by simp [weight] : 0 < r.weight 0) (h.le_tsum 0 (fun j _ => r.weight_nonneg j))

theorem mass_normalized (h : Summable r.weight) : HasSum r.mass 1 := by
  have he := h.hasSum.div_const (∑' j, r.weight j)
  change HasSum (fun n => r.weight n / ∑' j, r.weight j) 1
  simpa only [div_self (r.normalizer_pos h).ne'] using he

theorem mass_balance : GlobalBalance r.birth r.death r.mass := by
  apply DetailedBalance.globalBalance
  intro n
  simp only [mass, div_mul_eq_mul_div, r.weight_balance n]

theorem summable_of_normalized {p : ℕ → ℝ} (hp : GlobalBalance r.birth r.death p)
    (hh : HasSum p 1) : Summable r.weight := by
  have hn : p 0 ≠ 0 := by
    intro hz
    have he : p = 0 := by ext n; simp [r.eq_weight_mul hp n, hz]
    rw [he] at hh
    exact zero_ne_one (hasSum_zero.unique hh)
  have he : r.weight = fun n => (p 0)⁻¹ * p n := by
    ext n
    rw [r.eq_weight_mul hp n, inv_mul_cancel_left₀ hn]
  rw [he]
  exact hh.summable.mul_left _

theorem unique_mass {p : ℕ → ℝ} (hp : GlobalBalance r.birth r.death p)
    (hh : HasSum p 1) : p = r.mass := by
  have hs := r.summable_of_normalized hp hh
  have ht := (hs.hasSum.mul_left (p 0)).unique ((funext (r.eq_weight_mul hp)) ▸ hh)
  ext n
  rw [r.eq_weight_mul hp n, mass, eq_div_iff (r.normalizer_pos hs).ne']
  calc
    _ = (p 0 * ∑' j, r.weight j) * r.weight n := by ring
    _ = _ := by rw [ht, one_mul]

/-- A probability measure exists whenever the product weights are summable. -/
noncomputable def pmf (h : Summable r.weight) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (r.mass n), by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg (f := r.mass) (fun n => div_nonneg (r.weight_nonneg n) (r.normalizer_pos h).le)
      (r.mass_normalized h).summable, (r.mass_normalized h).tsum_eq]
    simp⟩

theorem singleton_mass (h : Summable r.weight) (n : ℕ) :
    (r.pmf h).toMeasure.real {n} = r.mass n := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ n (measurableSet_singleton n)]
  exact ENNReal.toReal_ofReal (div_nonneg (r.weight_nonneg n) (r.normalizer_pos h).le)

end Rates
end LeanQueueingTheory.BirthDeath

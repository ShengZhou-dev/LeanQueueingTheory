import LeanQueueingTheory.Queue.VacationPopulation
import Mathlib.Algebra.BigOperators.Intervals

/-! # Mean extra population under a vacation policy -/
namespace LeanQueueingTheory.Queue.VacationBacklog
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal
variable (B : Measure ℕ)

theorem label_lintegral (hi : Integrable (fun n : ℕ => (n:ℝ)) B) (f : ℕ → ℝ≥0∞) :
    ∫⁻ k, f k ∂extra B =
    (ENNReal.ofReal (∫ n : ℕ, (n:ℝ) ∂B))⁻¹ * ∫⁻ n, ∑ k ∈ range n, f k ∂B := by
  let E := BatchSize.eligible
  have hm : MeasurableSet E := .of_discrete
  rw [extra, lintegral_map Measurable.of_discrete measurable_snd,BatchSize.individuals,ProbabilityTheory.cond,lintegral_smul_measure,
    BatchSize.total_eq_mean B hi,smul_eq_mul,←lintegral_indicator hm,lintegral_prod]
  · congr 1
    apply lintegral_congr
    intro n
    have eq : (fun k : ℕ => E.indicator (fun w : ℕ × ℕ => f w.2) (n,k)) =
        (Finset.range n : Set ℕ).indicator f := by funext k; simp [E,BatchSize.eligible,Set.indicator]
    rw [eq,lintegral_indicator (range n).measurableSet,lintegral_finset]
    simp
  · exact Measurable.of_discrete.aemeasurable

private theorem triangular (n : ℕ) : ∑ k ∈ range n, (k:ℝ) = ((n:ℝ)^2-n)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

/-- Equation (6.7.18) follows by summing every label 0,...,b-1 in a busy
period of initial size b. The second moment also proves integrability of the
extra population; the ordinary queue may itself have infinite mean. -/
theorem mean_extra (hi : Integrable (fun n : ℕ => (n:ℝ)) B) (hm : 0 < ∫ n : ℕ, (n:ℝ) ∂B)
    (hs : Integrable (fun n : ℕ => (n:ℝ)^2) B) :
    Integrable (fun k : ℕ => (k:ℝ)) (extra B) ∧
    (∫ k : ℕ, (k:ℝ) ∂extra B) =
      ((∫ n : ℕ, (n:ℝ)^2 ∂B)-(∫ n : ℕ, (n:ℝ) ∂B))/(2*(∫ n : ℕ, (n:ℝ) ∂B)) := by
  let g := fun n : ℕ => ((n:ℝ)^2-n)/2
  have hg : Integrable g B := (hs.sub hi).div_const 2
  have hn (n : ℕ) : 0 ≤ g n := by
    dsimp [g]
    rw [←triangular]
    exact sum_nonneg fun k _ => Nat.cast_nonneg k
  have hfin (n : ℕ) : (∑ k ∈ range n, (k:ℝ≥0∞)) = ENNReal.ofReal (g n) := by
    dsimp [g]
    rw [←triangular,ENNReal.ofReal_sum_of_nonneg (fun k _ => Nat.cast_nonneg k)]
    simp
  have h := label_lintegral B hi (fun k => (k:ℝ≥0∞))
  simp_rw [hfin] at h
  rw [←ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hn)] at h
  have he : Integrable (fun k : ℕ => (k:ℝ)) (extra B) := by
    apply (lintegral_ofReal_ne_top_iff_integrable Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun k => Nat.cast_nonneg k)).mp
    simp only [ENNReal.ofReal_natCast,h]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne') ENNReal.ofReal_ne_top
  refine ⟨he,?_⟩
  have hcast := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hm.le,
    ENNReal.toReal_ofReal (integral_nonneg hn)] at hcast
  have eo := ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ fun k => Nat.cast_nonneg k)
  simp only [ENNReal.ofReal_natCast] at eo
  rw [←eo,ENNReal.toReal_ofReal (integral_nonneg fun k : ℕ => (Nat.cast_nonneg k : (0:ℝ)≤k))] at hcast
  rw [hcast]
  unfold g
  rw [integral_div,integral_sub hs hi]
  ring

end LeanQueueingTheory.Queue.VacationBacklog

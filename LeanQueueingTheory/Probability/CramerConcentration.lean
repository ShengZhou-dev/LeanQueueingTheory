import LeanQueueingTheory.Probability.CramerSample
import Mathlib.Probability.Moments.Variance

/-! # Concentration of a finite product sample around its mean -/
namespace LeanQueueingTheory.Probability.LargeDeviations.Cramer
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology ENNReal
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Every open neighborhood of the mean eventually carries at least half
of the sample-mean law. A finite second moment suffices. -/
theorem concentrate (h₂ : MemLp id 2 μ) {B : Set ℝ} (hB : IsOpen B)
    (hy : (∫ u, u ∂μ) ∈ B) : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (1/2) ≤ prob μ n B := by
  let y := ∫ u, u ∂μ
  obtain ⟨ε,hε,sub⟩ := Metric.isOpen_iff.mp hB y hy
  have he : 0 < ε^2 := sq_pos_of_pos hε
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2*variance id μ / ε^2)] with n hn hnvar
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let X := fun i : Fin n => fun u : Fin n → ℝ => u i
  let S := ∑ i, X i
  have lp (i) : MemLp (X i) 2 (sample μ n) := h₂.comp_measurePreserving (measurePreserving_eval _ i)
  have lpS : MemLp S 2 (sample μ n) := memLp_finsetSum' _ fun i _ => lp i
  have sx (u) : S u = ∑ i, u i := by simp [S,X]
  have m (i) : (∫ u, X i u ∂sample μ n) = y :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).hasLaw.integral_comp (f := id) h₂.aestronglyMeasurable
  have mean : (∫ u, S u ∂sample μ n) = n*y := by
    simp only [S,Finset.sum_apply,integral_finsetSum _ (fun i _ => (lp i).integrable one_le_two)]
    simp [m]
  have var : variance S (sample μ n) = n*variance id μ := by
    simpa [S,X] using variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => id) (fun _ => h₂)
  have cheb := meas_ge_le_variance_div_sq lpS (mul_pos hn' hε)
  rw [var,mean] at cheb
  let A := average n ⁻¹' Metric.ball y ε
  have incl : Aᶜ ⊆ {u | (n:ℝ)*ε ≤ |S u-(n:ℝ)*y|} := by
    intro u hu
    change ¬ dist (average n u) y < ε at hu
    have h := mul_le_mul_of_nonneg_right (le_of_not_gt hu) hn'.le
    rw [Real.dist_eq] at h
    change (n:ℝ)*ε ≤ _
    rw [sx,show (∑ i,u i)-(n:ℝ)*y = (average n u-y)*(n:ℝ) by
      unfold average; field_simp,abs_mul,abs_of_pos hn',mul_comm (n:ℝ)]
    exact h
  have bound : (n:ℝ)*variance id μ / ((n:ℝ)*ε)^2 ≤ 1/2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (mul_pos hn' hε)) (by norm_num)]
    nlinarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ he).mp hnvar) hn']
  have bad := (measure_mono incl).trans (cheb.trans (ENNReal.ofReal_le_ofReal bound))
  have bad' := ENNReal.toReal_mono ENNReal.ofReal_ne_top bad
  rw [←measureReal_def,probReal_compl_eq_one_sub ((measurable_average n) Metric.isOpen_ball.measurableSet),
    ENNReal.toReal_ofReal (by norm_num)] at bad'
  exact (ENNReal.ofReal_le_ofReal (show 1/2 ≤ (sample μ n).real A by linarith)).trans
    ((ofReal_measureReal (μ := sample μ n) (s := A)).le.trans (measure_mono (Set.preimage_mono sub)))

end
end LeanQueueingTheory.Probability.LargeDeviations.Cramer

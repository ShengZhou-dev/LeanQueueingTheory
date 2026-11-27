import LeanQueueingTheory.ContinuousTime.EquilibriumInterval
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Small-window arrival probabilities under equilibrium initialization -/
namespace LeanQueueingTheory.ContinuousTime.EquilibriumInterval
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]
noncomputable def residualLaw := (joint μ).map (fun z => z.2-z.1)

theorem residual_probability (hpos : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) : IsProbabilityMeasure (residualLaw μ) := by
  let : IsProbabilityMeasure (joint μ) := joint_isProbability μ (hpos.mono fun _ hx => hx.le) hi hm
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem residual_bounds (hpos : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real (Ioi t)*t/(∫ x, x ∂μ) ≤ cdf (residualLaw μ) t ∧
      cdf (residualLaw μ) t ≤ t/(∫ x, x ∂μ) := by
  rw [residualLaw, (equilibrium_cdfs μ (hpos.mono fun _ hx => hx.le) hi hm t).2]
  let F := fun u : ℝ => μ (Ioi u)
  let J := ∫⁻ u in Icc 0 t, F u
  have hu : J ≤ ENNReal.ofReal t := by
    calc
      J ≤ ∫⁻ _ in Icc 0 t, (1 : ℝ≥0∞) := lintegral_mono (fun _ => prob_le_one)
      _ = _ := by simp
  have hl : μ (Ioi t) * ENNReal.ofReal t ≤ J := by
    calc
      _ = ∫⁻ _ in Icc 0 t, μ (Ioi t) := by simp
      _ ≤ J := setLIntegral_mono' measurableSet_Icc (fun u hu => measure_mono (Ioi_subset_Ioi hu.2))
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  constructor
  · apply div_le_div_of_nonneg_right _ hm.le
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] using ENNReal.toReal_mono hfin hl
  · apply div_le_div_of_nonneg_right _ hm.le
    simpa [ENNReal.toReal_ofReal ht] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hu

theorem gap_small_window (hpos : ∀ᵐ x ∂μ, 0 < x) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k : ℕ => cdf μ (t/k)) atTop (𝓝 0) := by
  have hc : cdf μ 0 = 0 := by
    rw [cdf_eq_real, measureReal_def]
    have hz : μ (Iic 0) = 0 := by
      rw [show Iic (0 : ℝ) = {x | ¬0 < x} by ext x; simp]
      exact ae_iff.mp hpos
    simp [hz]
  have hh : Tendsto (fun k : ℕ => t/k) atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat t,
      Eventually.of_forall (fun k => div_nonneg ht (Nat.cast_nonneg k))⟩
  simpa [hc, Function.comp_def] using ((cdf μ).right_continuous 0).tendsto.comp hh

theorem residual_scaling (hpos : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k : ℕ => (k : ℝ)*cdf (residualLaw μ) (t/k)) atTop (𝓝 (t/(∫ x, x ∂μ))) := by
  have hsurv (u : ℝ) : μ.real (Ioi u) = 1 - cdf μ u := by
    rw [cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have hs : Tendsto (fun k : ℕ => μ.real (Ioi (t/k))*(t/(∫ x, x ∂μ))) atTop
      (𝓝 (t/(∫ x, x ∂μ))) := by
    simp_rw [hsurv]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (gap_small_window μ hpos ht)).mul_const (t/(∫ x, x ∂μ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs tendsto_const_nhds
  all_goals
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hb := residual_bounds μ hpos hi hm (div_nonneg ht hk'.le)
  · have hh := mul_le_mul_of_nonneg_left hb.1 hk'.le
    convert! hh using 1
    field_simp
  · have hh := mul_le_mul_of_nonneg_left hb.2 hk'.le
    convert! hh using 1
    field_simp

end LeanQueueingTheory.ContinuousTime.EquilibriumInterval

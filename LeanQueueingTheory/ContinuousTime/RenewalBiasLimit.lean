import LeanQueueingTheory.ContinuousTime.RenewalTranslate

/-! # Changing the step law in asymptotic harmonic averages

If a bounded uniformly continuous function is asymptotically harmonic for
one probability law, it has the same property for every absolutely
continuous change of that law. This includes arithmetic increments.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory Filter Set
open scoped Topology MeasureTheory ENNReal

theorem harmonic_change_of_law (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ac : ν ≪ μ) {f : ℝ → ℝ} (hu : UniformContinuous f) {B : ℝ} (bound : ∀ x, |f x| ≤ B)
    (eq : Tendsto (fun t => f t - ∫ y, f (t-y) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun t => f t - ∫ y, f (t-y) ∂ν) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨F,φ,hφ,H⟩ := translate_subsequence hu bound s
  let t := s ∘ φ
  have ht : Tendsto t atTop atTop := hs.comp hφ.tendsto_atTop
  have point (x : ℝ) : Tendsto (fun n => f (t n+x)) atTop (𝓝 (F x)) := H x
  have harmonic (x : ℝ) : (∫ y, F (x-y) ∂μ) = F x :=
    (sub_eq_zero.mp (tendsto_nhds_unique
      ((point x).sub (translated_integral hu.continuous bound point μ x))
      (eq.comp (tendsto_atTop_add_const_right atTop x ht)))).symm
  have bF (x : ℝ) : |F x| ≤ B := le_of_tendsto (point x).abs (Eventually.of_forall fun _ => bound _)
  have h := harmonic_shift_ae μ F.continuous bF harmonic 0
  have same := integral_congr_ae (ac.ae_le h)
  have conv := (point 0).sub (translated_integral hu.continuous bound point ν 0)
  rw [same, integral_const, probReal_univ, one_smul, sub_self] at conv
  exact ⟨φ, by simpa only [add_zero, t, Function.comp_apply] using conv⟩

/-- Positive linear scale, also defined before the observation origin. -/
def horizonScale (t : ℝ) := 1 + max t 0

theorem horizonScale_pos (t : ℝ) : 0 < horizonScale t := by dsimp [horizonScale]; positivity

theorem horizonScale_shift (u : ℝ) :
    Tendsto (fun t : ℝ => horizonScale (t-u)/horizonScale t) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := u)).div_atTop
    (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)
  have H := tendsto_const_nhds (x := (1:ℝ)) |>.sub h
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (max (0:ℝ) u)] with t ht
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  rw [horizonScale, horizonScale, max_eq_left (sub_nonneg.mpr h₂), max_eq_left h₁]
  simp only [id_eq]
  field_simp [show (1:ℝ)+t ≠ 0 by linarith]
  ring

/-- Scaling the convolution by the final horizon or scaling each summand by
its own remaining horizon makes an asymptotically vanishing difference. -/
theorem scaled_delay_error (ν : Measure ℝ) [IsProbabilityMeasure ν] (hn : ∀ᵐ u ∂ν, 0 ≤ u)
    {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (bound : ∀ t, |f t| ≤ B) :
    Tendsto (fun t : ℝ => ∫ u, f (t-u)*(horizonScale (t-u)/horizonScale t-1) ∂ν) atTop (𝓝 0) := by
  have hc : Continuous horizonScale := continuous_const.add (continuous_id.max continuous_const)
  have pos : 0 ≤ B := (abs_nonneg _).trans (bound 0)
  have frac (t u : ℝ) (hu : 0 ≤ u) : horizonScale (t-u) / horizonScale t ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (horizonScale_pos _).le (horizonScale_pos _).le,?_⟩
    rw [div_le_one (horizonScale_pos _)]
    exact add_le_add_right (max_le_max_right _ (sub_le_self _ hu)) _
  have H := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := atTop (α := ℝ))
    (F := fun t u => f (t-u)*(horizonScale (t-u)/horizonScale t-1)) (f := fun _ => 0)
    (fun _ => B) (Eventually.of_forall fun t => by fun_prop)
    (Eventually.of_forall fun t => hn.mono fun u hu => by
      rw [Real.norm_eq_abs,abs_mul]
      have h := frac t u hu
      calc
        _ ≤ B*1 := mul_le_mul (bound _) (abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩)
          (abs_nonneg _) pos
        _ = _ := mul_one _)
    (integrable_const _) (ae_of_all _ fun u => by
      have hh := (horizonScale_shift u).sub_const 1
      rw [sub_self] at hh
      have upper := hh.abs.const_mul B
      rw [abs_zero,mul_zero] at upper
      apply squeeze_zero_norm' _ upper
      exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_mul]; gcongr; exact bound _)
  simpa using H

end LeanQueueingTheory.ContinuousTime.Renewal

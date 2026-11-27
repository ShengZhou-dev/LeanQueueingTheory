import LeanQueueingTheory.ContinuousTime.RenewalConvolution
import LeanQueueingTheory.ContinuousTime.RenewalLengthBias
import LeanQueueingTheory.ContinuousTime.RenewalScaledChange

/-! # Local comparison of indexed and unindexed renewal visits

For a continuous compact causal test, weighting the visits by their index
and dividing by the horizon is asymptotically equivalent to weighting them
by the reciprocal mean gap. The difference tends to zero even if the
individual local masses oscillate on a lattice.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory Set Filter
open scoped MeasureTheory Topology ENNReal

private theorem bounded_over_scale {f : ℝ → ℝ} {B : ℝ} (bound : ∀ t, |f t| ≤ B) :
    Tendsto (fun t => f t/horizonScale t) atTop (𝓝 0) := by
  have h : Tendsto horizonScale atTop atTop := tendsto_atTop_mono
    (fun t => (le_max_left t 0).trans (by dsimp [horizonScale]; linarith)) tendsto_id
  apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := B)).div_atTop h)
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (horizonScale_pos _)]
    exact div_le_div_of_nonneg_right (bound t) (horizonScale_pos _).le

theorem indexed_renewal_test (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ x ∂μ, 0 < x)
    (hi : Integrable (fun x : ℝ => x) μ) (hm : 0 < ∫ x, x ∂μ)
    {g : ℝ → ℝ} (hg : Continuous g) (hk : HasCompactSupport g) (before : ∀ t < 0, g t = 0) :
    Tendsto (fun t => reward (visits μ ∗ visits μ) g t/t -
      (∫ x, x ∂μ)⁻¹ * reward (visits μ) g t) atTop (𝓝 0) := by
  let U := visits μ
  let D := U ∗ U
  let m := ∫ x, x ∂μ
  let c := (ENNReal.ofReal m)⁻¹
  let ν := c • lengthMeasure μ
  let J := reward D g
  let p := reward U g
  have hn := hp.mono fun _ h => h.le
  have un := visits_nonneg μ hn
  have uf := visits_Iic_lt_top μ hp
  let : IsLocallyFiniteMeasure U := visits_locally_finite μ hp
  have df (t) : D (Iic t) < ∞ := (conv_Iic_bound U U un un t).trans_lt (ENNReal.mul_lt_top (uf t) (uf t))
  let : IsLocallyFiniteMeasure D := locally_finite_Iic df
  have dn : ∀ᵐ x ∂D, 0 ≤ x := conv_nonneg U U un un
  have ac : ν ≪ μ := (withDensity_absolutelyContinuous μ ENNReal.ofReal).smul_left c
  let : IsProbabilityMeasure ν := ⟨by
    change (c • lengthMeasure μ) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, lengthMeasure_mass μ hn hi]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top⟩
  have cr : c.toReal = m⁻¹ := by simp [c, ENNReal.toReal_ofReal hm.le, m]
  have j (t) : J t = reward U p t := reward_conv U U t (compact_reward_integrable D hg hk t)
  obtain ⟨pu,B,pb⟩ := compact_reward_regular μ hp hi hm hg hk
  obtain ⟨C,cp,cap⟩ := visits_horizon_bound μ hp hi hm
  have ⟨ju,jb⟩ := scaled_reward_regular uf cp cap pu pb (fun _ ht => reward_before un before ht)
  have coords : (fun t => J t/horizonScale t) = (fun t => reward U p t/horizonScale t) := by
    ext t; rw [j]
  have step : D = U + μ ∗ D := by
    calc
      _ = (Measure.dirac 0 + μ ∗ U) ∗ U := congrArg (· ∗ U) (visits_equation μ)
      _ = _ := by rw [Measure.add_conv, Measure.dirac_zero_conv, Measure.conv_assoc]
  have simple (t) : J t - ∫ y, J (t-y) ∂μ = p t := by
    have i := compact_reward_integrable D hg hk t
    have ic := i.mono_measure ((Measure.le_add_left (le_refl (μ ∗ D))).trans_eq step.symm)
    have eq := congrArg (fun M => reward M g t) step
    rw [show reward (U + μ ∗ D) g t = p t + reward (μ ∗ D) g t from
      integral_add_measure (compact_reward_integrable U hg hk t) ic, reward_conv _ _ t ic] at eq
    exact sub_eq_iff_eq_add.mpr eq
  have z : Tendsto (fun t => (J t-∫ y, J (t-y) ∂ν)/horizonScale t) atTop (𝓝 0) :=
    scaled_change_of_law μ ν ac hn J (coords ▸ ju) (fun t => by rw [j]; exact jb t)
      (by simp_rw [simple]; exact bounded_over_scale pb)
  let g₁ := fun x : ℝ => x*g x
  have hc₁ : HasCompactSupport g₁ := hk.mul_left
  have cont₁ : Continuous g₁ := continuous_id.mul hg
  obtain ⟨_,B₁,b₁⟩ := compact_reward_regular μ hp hi hm cont₁ hc₁
  have mark : ν ∗ D = c • lengthMeasure U := by
    rw [length_visits μ hn, Measure.conv_assoc]
    exact Measure.conv_smul_left (lengthMeasure μ) D c
  let : IsLocallyFiniteMeasure (ν ∗ D) := locally_finite_Iic fun t =>
    (conv_Iic_bound ν D (ac.ae_le hn) dn t).trans_lt (ENNReal.mul_lt_top (measure_lt_top _ _) (df t))
  have average (t : ℝ) : (∫ y, J (t-y) ∂ν) = m⁻¹*(t*p t-reward U g₁ t) := by
    rw [← show reward (ν ∗ D) g t = ∫ y, J (t-y) ∂ν from reward_conv ν D t
      (compact_reward_integrable (ν ∗ D) hg hk t), mark]
    change (∫ s, g (t-s) ∂(c • U.withDensity ENNReal.ofReal)) = _
    rw [integral_smul_measure, smul_eq_mul, cr, integral_withDensity_eq_integral_toReal_smul
      ENNReal.measurable_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1
    have E : (fun s : ℝ => (ENNReal.ofReal s).toReal • g (t-s)) =ᵐ[U]
        fun s => t*g (t-s) - g₁ (t-s) := un.mono fun s hs => by
      simp only [ENNReal.toReal_ofReal hs, smul_eq_mul, g₁]
      ring
    rw [integral_congr_ae E, integral_sub ((compact_reward_integrable U hg hk t).const_mul t)
      (compact_reward_integrable U cont₁ hc₁ t), integral_const_mul]
    rfl
  simp_rw [average] at z
  have r := (bounded_over_scale b₁).const_mul m⁻¹
  have h := z.sub r
  simp only [mul_zero, sub_zero] at h
  have ratio : Tendsto (fun t : ℝ => horizonScale t / t) atTop (𝓝 1) := by
    have e := (tendsto_inv_atTop_zero (𝕜 := ℝ)).add_const 1
    rw [zero_add] at e
    apply e.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [horizonScale,max_eq_left ht.le,add_div,div_self ht.ne',one_div]
  have final := h.mul ratio
  rw [zero_mul] at final
  apply final.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change ((J t-m⁻¹*(t*p t-reward U g₁ t))/horizonScale t-m⁻¹*(reward U g₁ t/horizonScale t))*
    (horizonScale t/t) = J t/t-m⁻¹*p t
  field_simp [ht.ne', (horizonScale_pos t).ne']
  ring

end LeanQueueingTheory.ContinuousTime.Renewal

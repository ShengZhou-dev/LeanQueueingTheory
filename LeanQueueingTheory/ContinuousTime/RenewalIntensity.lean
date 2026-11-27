import LeanQueueingTheory.ContinuousTime.RenewalMeasure

/-! # Intensity under equilibrium initialization

Convolution of the equilibrium first-delay law with the ordinary renewal
measure is constant intensity on the positive time axis. This identifies the
mean at every horizon directly from the gap law, including arithmetic laws.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal

open MeasureTheory Set
open scoped ENNReal MeasureTheory
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem visits_nonneg (hn : ∀ᵐ u ∂μ, 0 ≤ u) : ∀ᵐ s ∂visits μ, 0 ≤ s := by
  apply Measure.ae_sum_iff.mpr
  intro n
  induction n with
  | zero => simp [epochWithOrigin]
  | succ n ih =>
    rw [epochWithOrigin_succ, Measure.conv]
    apply (ae_map_iff (by fun_prop) measurableSet_Ici).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ih,
      Measure.quasiMeasurePreserving_snd.ae hn] with z h₁ h₂
    exact add_nonneg h₁ h₂

/-- At negative times the renewal crossing mass vanishes. -/
theorem crossing_all_times (hp : ∀ᵐ x ∂μ, 0 < x) (t : ℝ) :
    (∫⁻ s, crossing μ t s ∂visits μ) = (Ici (0 : ℝ)).indicator 1 t := by
  by_cases ht : 0 ≤ t
  · simpa [Set.indicator_of_mem (show t ∈ Ici 0 from ht)] using renewal_crossing μ hp ht
  rw [indicator_of_notMem (show t ∉ Ici 0 from ht)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [visits_nonneg μ (hp.mono fun _ h => h.le)] with s hs
  exact indicator_of_notMem (show s ∉ Iic t from fun h => ht (hs.trans h)) _

/-- A single bound controls visits in every interval of a fixed positive width
whose gap tail has positive mass. -/
theorem visits_window_bound (hp : ∀ᵐ x ∂μ, 0 < x) (h t : ℝ) (htail : μ (Ioi h) ≠ 0) :
    visits μ (Icc (t-h) t) ≤ 1 / μ (Ioi h) := by
  apply (ENNReal.le_div_iff_mul_le (.inl htail) (.inl (measure_ne_top _ _))).mpr
  calc
    _ = ∫⁻ s, (Icc (t-h) t).indicator (fun _ => μ (Ioi h)) s ∂visits μ := by
      simp [lintegral_indicator measurableSet_Icc, mul_comm]
    _ ≤ ∫⁻ s, crossing μ t s ∂visits μ := by
      apply lintegral_mono
      intro s
      by_cases hs : s ∈ Icc (t-h) t
      · rw [indicator_of_mem hs, crossing, indicator_of_mem (show s ∈ Iic t from hs.2)]
        exact measure_mono (Ioi_subset_Ioi (by linarith [hs.1]))
      · simp [indicator_of_notMem hs]
    _ ≤ 1 := by rw [crossing_all_times μ hp]; simp [indicator_apply]; split <;> simp

/-- The unnormalized equilibrium delay density on the real line. -/
noncomputable def survivalDensity (μ : Measure ℝ) : ℝ → ℝ≥0∞ :=
  (Ici 0).indicator (fun u => μ (Ioi u))

omit [IsProbabilityMeasure μ] in
@[fun_prop] theorem measurable_survivalDensity : Measurable (survivalDensity μ) :=
  (show Antitone (fun u : ℝ => μ (Ioi u)) from
    fun _ _ hab => measure_mono (Ioi_subset_Ioi hab)).measurable.indicator measurableSet_Ici

theorem residual_density (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) :
    EquilibriumInterval.residualLaw μ =
      (ENNReal.ofReal (∫ x, x ∂μ))⁻¹ • volume.withDensity (survivalDensity μ) := by
  let := EquilibriumInterval.residual_probability μ hp hi hm
  apply Measure.ext_of_Iic
  intro t
  have mass := EquilibriumInterval.mass_eq_mean μ (hp.mono fun _ h => h.le) hi
  rw [EquilibriumInterval.occupation, Measure.restrict_apply_univ] at mass
  rw [EquilibriumInterval.residualLaw, Measure.map_apply (by fun_prop) measurableSet_Iic]
  change ((volume.prod μ) EquilibriumInterval.region)⁻¹ *
    EquilibriumInterval.occupation μ ((fun z : ℝ × ℝ => z.2-z.1) ⁻¹' Iic t) = _
  rw [mass, EquilibriumInterval.residual_occupation μ, EquilibriumInterval.age_occupation μ,
    Measure.smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_Iic, survivalDensity,
    lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  rfl

omit [IsProbabilityMeasure μ] in
theorem survivalDensity_sub (s t : ℝ) : survivalDensity μ (t-s) = crossing μ t s := by
  simp only [survivalDensity, crossing, indicator_apply, mem_Ici, mem_Iic, sub_nonneg]

/-- The mean measure of all delayed arrivals when the first arrival has
the equilibrium delay and all subsequent gaps have the ordinary law. -/
theorem equilibrium_intensity (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) :
    visits μ ∗ EquilibriumInterval.residualLaw μ =
      (ENNReal.ofReal (∫ x, x ∂μ))⁻¹ • volume.restrict (Ici 0) := by
  let := EquilibriumInterval.residual_probability μ hp hi hm
  let c := (ENNReal.ofReal (∫ x, x ∂μ))⁻¹
  apply Measure.ext_of_lintegral
  intro f hf
  have translate (s : ℝ) :
      (∫⁻ u, survivalDensity μ u * f (s+u)) = ∫⁻ t, survivalDensity μ (t-s) * f t := by
    simpa using lintegral_add_left_eq_self (μ := volume)
      (fun t : ℝ => survivalDensity μ (t-s) * f t) s
  have inner (s : ℝ) : (∫⁻ u, f (s+u) ∂EquilibriumInterval.residualLaw μ) =
      c * ∫⁻ t, survivalDensity μ (t-s) * f t := by
    rw [residual_density μ hp hi hm, lintegral_smul_measure, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_survivalDensity μ)
        (show Measurable (fun u : ℝ => f (s+u)) from hf.comp (measurable_const.add measurable_id))]
    exact congrArg (c * ·) (translate s)
  rw [Measure.lintegral_conv hf, lintegral_smul_measure, smul_eq_mul]
  simp_rw [inner]
  have joint : Measurable (fun z : ℝ × ℝ => survivalDensity μ (z.2-z.1) * f z.2) :=
    ((measurable_survivalDensity μ).comp (measurable_snd.sub measurable_fst)).mul
      (hf.comp measurable_snd)
  rw [lintegral_const_mul c joint.lintegral_prod_right,
    lintegral_lintegral_swap (show AEMeasurable _ ((visits μ).prod volume) from joint.aemeasurable)]
  congr 1
  rw [← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro t
  simp_rw [survivalDensity_sub, lintegral_mul_const _ (measurable_crossing μ t), crossing_all_times μ hp]
  by_cases ht : t ∈ Ici (0 : ℝ) <;> simp [ht]

end LeanQueueingTheory.ContinuousTime.Renewal

import LeanQueueingTheory.ContinuousTime.RenewalIntensity

/-! # Elementary renewal theorem for arbitrary positive gap laws

An independent equilibrium first delay turns ordinary visits into constant
intensity. Comparing the delayed and ordinary masses at two nearby horizons
gives the linear growth rate, without a nonarithmetic assumption. Convolution
with any finite nonnegative delay measure preserves this rate up to its mass.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped MeasureTheory ENNReal Topology

theorem convolution_Iic (m ν : Measure ℝ) [SFinite ν] (t : ℝ) :
    (m ∗ ν) (Iic t) = ∫⁻ s, ν (Iic (t-s)) ∂m := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.prod_apply (measurable_add measurableSet_Iic)]
  apply lintegral_congr
  intro s
  congr 1
  ext x
  change s+x ≤ t ↔ x ≤ t-s
  constructor <;> intro h <;> linarith

theorem shift_bounds (ν U : Measure ℝ) [SFinite U] (hn : ∀ᵐ s ∂ν, 0 ≤ s) (a t : ℝ) :
    ν (Iic a) * U (Iic (t-a)) ≤ (ν ∗ U) (Iic t) ∧
      (ν ∗ U) (Iic t) ≤ ν univ * U (Iic t) := by
  rw [convolution_Iic]
  constructor
  · rw [mul_comm, ← lintegral_indicator_const measurableSet_Iic]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ Iic a
    · rw [indicator_of_mem hx]
      exact measure_mono (Iic_subset_Iic.mpr (sub_le_sub_left hx t))
    · simp [indicator_of_notMem hx]
  · rw [mul_comm, ← lintegral_const]
    exact lintegral_mono_ae (hn.mono fun _ h => measure_mono (Iic_subset_Iic.mpr (sub_le_self _ h)))

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem residual_nonneg : ∀ᵐ x ∂EquilibriumInterval.residualLaw μ, 0 ≤ x := by
  apply (ae_map_iff (by fun_prop) measurableSet_Ici).mpr
  apply ae_cond_of_forall_mem
    ((measurableSet_le measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd))
  exact fun z hz => sub_nonneg.mpr hz.2.le

theorem equilibrium_intensity_Iic (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) (t : ℝ) :
    (EquilibriumInterval.residualLaw μ ∗ visits μ) (Iic t) =
      (ENNReal.ofReal (∫ x, x ∂μ))⁻¹ * ENNReal.ofReal t := by
  let := EquilibriumInterval.residual_probability μ hp hi hm
  rw [Measure.conv_comm, equilibrium_intensity μ hp hi hm, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Iic, Iic_inter_Ici, volume_Icc, sub_zero]

theorem elementary_renewal (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) :
    Tendsto (fun t : ℝ => (visits μ).real (Iic t) / t) atTop (𝓝 (∫ x, x ∂μ)⁻¹) := by
  let R := EquilibriumInterval.residualLaw μ
  let m := ∫ x, x ∂μ
  let : IsProbabilityMeasure R := EquilibriumInterval.residual_probability μ hp hi hm
  have bounds (a t : ℝ) := shift_bounds R (visits μ) (residual_nonneg μ) a t
  have eq (t : ℝ) : (R ∗ visits μ) (Iic t) = (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal t :=
    equilibrium_intensity_Iic μ hp hi hm t
  have lo (t : ℝ) (ht : 0 ≤ t) : m⁻¹*t ≤ (visits μ).real (Iic t) := by
    have h := (bounds 0 t).2
    rw [eq, measure_univ, one_mul] at h
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hm.le, ENNReal.toReal_ofReal ht, m] using
      ENNReal.toReal_mono (visits_Iic_lt_top μ hp t).ne h
  have upper (a t : ℝ) (ha : 0 ≤ t+a) : cdf R a * (visits μ).real (Iic t) ≤ m⁻¹ * (t+a) := by
    have h := (bounds a (t+a)).1
    rw [add_sub_cancel_right, eq] at h
    have hf : (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (t+a) ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne') ENNReal.ofReal_ne_top
    simpa [cdf_eq_real, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hm.le, ENNReal.toReal_ofReal ha, m] using ENNReal.toReal_mono hf h
  have hc : Tendsto (fun t : ℝ => cdf R (sqrt t)) atTop (𝓝 1) :=
    (tendsto_cdf_atTop R).comp tendsto_sqrt_atTop
  have hs : Tendsto (fun t : ℝ => sqrt t / t) atTop (𝓝 0) := by
    simpa only [sqrt_div_self, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop
  have hu : Tendsto (fun t : ℝ => m⁻¹*(1+sqrt t/t) / cdf R (sqrt t)) atTop (𝓝 m⁻¹) := by
    simpa [Pi.div_def] using ((tendsto_const_nhds (x := m⁻¹)).mul ((tendsto_const_nhds (x := (1:ℝ))).add hs)).div hc one_ne_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := m⁻¹)) hu
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (le_div_iff₀ ht).mpr (lo t ht.le)
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hc.eventually_const_lt zero_lt_one] with t ht hF
    apply (le_div_iff₀ hF).mpr
    have h := upper (sqrt t) t (add_nonneg ht.le (sqrt_nonneg _))
    rw [div_mul_eq_mul_div, show 1+sqrt t/t = (t+sqrt t)/t by rw [add_div, div_self ht.ne'], ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by simpa only [mul_comm (cdf R (sqrt t))] using h) ht.le

/-- A fixed finite convolution factor contributes just its total mass to the
linear renewal asymptotic. Its delay need have no finite first moment. -/
theorem elementary_renewal_convolution (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) (G : Measure ℝ) [IsFiniteMeasure G] (hn : ∀ᵐ x ∂G, 0 ≤ x) :
    Tendsto (fun t : ℝ => (G ∗ visits μ).real (Iic t) / t) atTop
      (𝓝 (G.real univ * (∫ x, x ∂μ)⁻¹)) := by
  let U := visits μ
  let m := ∫ x, x ∂μ
  have hU := elementary_renewal μ hp hi hm
  let b := fun t : ℝ => t - sqrt t
  have hs : Tendsto (fun t : ℝ => sqrt t / t) atTop (𝓝 0) := by
    simpa only [sqrt_div_self, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop
  have hb : Tendsto (fun t : ℝ => b t / t) atTop (𝓝 1) := by
    have H := (tendsto_const_nhds (x := (1:ℝ))).sub hs
    rw [sub_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [b, sub_div, ht.ne']
  have hbTop : Tendsto b atTop atTop := by
    apply tendsto_atTop_mono' _ _ ((tendsto_id (α := ℝ)).atTop_mul_const (by norm_num : 0 < (1/2 : ℝ)))
    filter_upwards [hb.eventually_const_lt (by norm_num : (1/2 : ℝ) < 1), eventually_gt_atTop (0 : ℝ)] with t h ht
    have := (lt_div_iff₀ ht).mp h
    simpa only [id_eq, mul_comm] using this.le
  have hshift : Tendsto (fun t : ℝ => U.real (Iic (b t))/t) atTop (𝓝 m⁻¹) := by
    have h := (hU.comp hbTop).mul hb
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [hbTop.eventually_gt_atTop 0] with t ht
    change U.real (Iic (b t)) / b t * (b t / t) = _
    field_simp [ht.ne']
  have hG : Tendsto (fun t : ℝ => G.real (Iic (sqrt t))) atTop (𝓝 (G.real univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ((tendsto_measure_Iic_atTop G).comp tendsto_sqrt_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hG.mul hshift) (hU.const_mul (G.real univ))
  all_goals
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have B := shift_bounds G U hn (sqrt t) t
    have hf : G univ * U (Iic t) ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top _ _) (visits_Iic_lt_top μ hp _).ne
  · simpa [measureReal_def, ENNReal.toReal_mul, mul_div_assoc] using
      div_le_div_of_nonneg_right (ENNReal.toReal_mono (ne_top_of_le_ne_top hf B.2) B.1) ht.le
  · simpa [measureReal_def, ENNReal.toReal_mul, mul_div_assoc] using
      div_le_div_of_nonneg_right (ENNReal.toReal_mono hf B.2) ht.le

end LeanQueueingTheory.ContinuousTime.Renewal

import LeanQueueingTheory.ContinuousTime.ElementaryRenewal

/-! # Translation-uniform control of the renewal measure

A positive fraction of equilibrium first delays is bounded by one fixed
constant. Adding this delay to all visits in a window embeds them in a
slightly larger window of the constant-intensity measure. The bound grows
at most linearly in the window width.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory Topology

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem visits_locally_finite (hp : ∀ᵐ x ∂μ, 0 < x) : IsLocallyFiniteMeasure (visits μ) :=
  ⟨fun x => ⟨Iic (x+1), Iic_mem_nhds (by linarith), visits_Iic_lt_top μ hp _⟩⟩

theorem uniform_window_bound (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) :
    ∃ a C : ℝ, 0 ≤ a ∧ 0 < C ∧ ∀ z w : ℝ, 0 ≤ w →
      (visits μ).real (Icc z (z+w)) ≤ C*(w+a) := by
  let R := EquilibriumInterval.residualLaw μ
  let U := visits μ
  let m := ∫ x, x ∂μ
  let : IsProbabilityMeasure R := EquilibriumInterval.residual_probability μ hp hi hm
  obtain ⟨a,ha,hF⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tendsto_cdf_atTop R).eventually_const_lt zero_lt_one)).exists
  have mass : R (Icc 0 a) = R (Iic a) := by
    apply measure_congr
    filter_upwards [residual_nonneg μ] with s hs
    exact propext (and_iff_right hs)
  refine ⟨a, m⁻¹ / cdf R a, ha, div_pos (inv_pos.mpr hm) hF, ?_⟩
  intro z w hw
  have incl : (Icc 0 a) ×ˢ (Icc z (z+w)) ⊆
      (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Icc z (z+w+a) := by
    rintro ⟨s,y⟩ ⟨⟨hs,hs'⟩,hy,hy'⟩
    exact ⟨by dsimp at *; linarith, by dsimp at *; linarith⟩
  have h : R (Iic a) * U (Icc z (z+w)) ≤
      (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (w+a) := by
    calc
      _ = (R.prod U) ((Icc 0 a) ×ˢ (Icc z (z+w))) := by rw [Measure.prod_prod, mass]
      _ ≤ (R ∗ U) (Icc z (z+w+a)) := by
        rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Icc]
        exact measure_mono incl
      _ ≤ _ := by
        rw [Measure.conv_comm, equilibrium_intensity μ hp hi hm, Measure.smul_apply, smul_eq_mul]
        apply mul_le_mul_right
        simpa [Real.volume_Icc, show z+w+a-z = w+a by ring] using
          (Measure.restrict_le_self (s := Ici (0:ℝ)) (μ := volume) (Icc z (z+w+a)))
  have fin : (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (w+a) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne') ENNReal.ofReal_ne_top
  have real := ENNReal.toReal_mono fin h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hm.le, ENNReal.toReal_ofReal (add_nonneg hw ha)] at real
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hF).mpr
  simpa only [cdf_eq_real, measureReal_def, mul_comm ((R (Iic a)).toReal)] using real

end LeanQueueingTheory.ContinuousTime.Renewal

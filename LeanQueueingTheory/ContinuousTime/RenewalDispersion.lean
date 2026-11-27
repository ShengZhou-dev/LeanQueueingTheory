import LeanQueueingTheory.ContinuousTime.RenewalTailMeasure
import LeanQueueingTheory.ContinuousTime.RenewalCountMeasure
import Mathlib.Probability.Moments.Variance

/-! # Long-window dispersion for equilibrium renewal counts

An independent equilibrium delay splits the time axis exactly. This cancels
the squared mean at finite horizons. The remaining quantity is a convolution
with a finite tail measure, so the elementary renewal theorem suffices even
for arithmetic gaps or for a gap law with infinite third moment.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal

open MeasureTheory ProbabilityTheory Filter Set
open scoped MeasureTheory ENNReal Topology

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem tail_calendar_balance (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) :
    calendar ∗ visits μ = (ENNReal.ofReal (∫ x, x ∂μ))⁻¹ • (calendar ∗ calendar) +
      tailMeasure (EquilibriumInterval.residualLaw μ) ∗ visits μ := by
  let R := EquilibriumInterval.residualLaw μ
  let : IsProbabilityMeasure R := EquilibriumInterval.residual_probability μ hp hi hm
  calc
    _ = (R ∗ calendar + tailMeasure R) ∗ visits μ :=
      congrArg (· ∗ visits μ) (calendar_split R (residual_nonneg μ))
    _ = _ := by
      rw [Measure.add_conv, Measure.conv_comm R calendar, Measure.conv_assoc,
        Measure.conv_comm R (visits μ), equilibrium_intensity μ hp hi hm, Measure.conv_smul_right]
      rfl

theorem residual_tail_mass (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) (h₂ : Integrable (fun x : ℝ => x^2) μ) :
    tailMeasure (EquilibriumInterval.residualLaw μ) univ =
      ENNReal.ofReal ((∫ x, x^2 ∂μ) / (2*∫ x, x ∂μ)) := by
  obtain ⟨hI, hE⟩ := EquilibriumInterval.residual_mean μ (hp.mono fun _ h => h.le) hi hm h₂
  rw [tailMeasure_mass _ (residual_nonneg μ), ← ofReal_integral_eq_lintegral_ofReal
    (f := fun x : ℝ => x) hI (residual_nonneg μ), hE]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : DelayedStream P (EquilibriumInterval.residualLaw μ) μ)

omit [IsProbabilityMeasure P] in
theorem equilibrium_count_mean (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, ((S.epochs ω).count t : ℝ) ∂P) = (∫ x, x ∂μ)⁻¹*t := by
  let := EquilibriumInterval.residual_probability μ hp hi hm
  have hc := Epochs.measurable_count S.measurable_epochs (measurable_const (a := t))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun ω => Nat.cast_nonneg ((S.epochs ω).count t)))
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hc).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast, S.count_mean_measure, equilibrium_intensity_Iic μ hp hi hm,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hm.le, ENNReal.toReal_ofReal ht]

/-- Exact finite-time cancellation of the two quadratic terms. -/
theorem equilibrium_count_variance (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) (h₂ : Integrable (fun x : ℝ => x^2) μ) {t : ℝ} (ht : 0 < t) :
    variance (fun ω => ((S.epochs ω).count t : ℝ)) P / ((∫ x, x ∂μ)⁻¹*t) =
      2*((tailMeasure (EquilibriumInterval.residualLaw μ) ∗ visits μ).real (Iic t)/t)-1 := by
  let R := EquilibriumInterval.residualLaw μ
  let G := tailMeasure R
  let m := ∫ x, x ∂μ
  let c := (ENNReal.ofReal m)⁻¹
  let : IsProbabilityMeasure R := EquilibriumInterval.residual_probability μ hp hi hm
  have gmass := residual_tail_mass μ hp hi hm h₂
  let : IsFiniteMeasure G := ⟨by change tailMeasure _ univ < ∞; rw [gmass]; exact ENNReal.ofReal_lt_top⟩
  have gc : (G ∗ visits μ) (Iic t) ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (measure_ne_top G univ) (visits_Iic_lt_top μ hp t).ne)
    (shift_bounds G (visits μ) (tailMeasure_nonneg R) 0 t).2
  have cf : c ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  have cr : c.toReal = m⁻¹ := by simp [c, ENNReal.toReal_ofReal hm.le, m]
  have eq := S.count_second_measure t
  rw [equilibrium_intensity_Iic μ hp hi hm, Measure.conv_comm (EquilibriumInterval.residualLaw μ),
    equilibrium_intensity μ hp hi hm] at eq
  change (∫⁻ ω, ((S.epochs ω).count t : ℝ≥0∞)^2 ∂P) + c*ENNReal.ofReal t =
    2 * (((c • calendar) ∗ visits μ) (Iic t)) at eq
  rw [Measure.conv_smul_left, Measure.smul_apply, smul_eq_mul, tail_calendar_balance μ hp hi hm,
    Measure.add_apply, Measure.smul_apply, smul_eq_mul, calendar_square ht.le] at eq
  change _ = 2*(c*(c*ENNReal.ofReal (t^2/2)+(G ∗ visits μ) (Iic t))) at eq
  have rf := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top cf (ENNReal.ofReal_ne_top (r := t^2/2)), gc⟩
  have finite := ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (ENNReal.mul_ne_top cf rf)
  have lf : (∫⁻ ω, ((S.epochs ω).count t : ℝ≥0∞)^2 ∂P) ≠ ∞ :=
    (ENNReal.add_ne_top.mp (eq ▸ finite)).1
  let X := fun ω => ((S.epochs ω).count t : ℝ)
  have mx : Measurable X := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
    (Epochs.measurable_count S.measurable_epochs (measurable_const (a := t)))
  have ofsq (ω) : ENNReal.ofReal (X ω ^2) = ((S.epochs ω).count t : ℝ≥0∞)^2 := by
    simp [X, ENNReal.ofReal_pow (Nat.cast_nonneg _)]
  have I : Integrable (fun ω => X ω ^ 2) P := by
    apply (lintegral_ofReal_ne_top_iff_integrable (mx.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => sq_nonneg (X ω))).mp
    simpa only [ofsq] using lf
  have ie := ofReal_integral_eq_lintegral_ofReal I (ae_of_all _ fun ω => sq_nonneg (X ω))
  simp_rw [ofsq] at ie
  have q := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_add lf (ENNReal.mul_ne_top cf ENNReal.ofReal_ne_top), ← ie,
    ENNReal.toReal_ofReal (integral_nonneg fun ω => sq_nonneg (X ω)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht.le, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top cf ENNReal.ofReal_ne_top) gc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ t^2/2), cr] at q
  change variance X P / (m⁻¹*t) = 2*(((G ∗ visits μ) (Iic t)).toReal/t)-1
  have mean : (∫ ω, X ω ∂P) = m⁻¹*t := equilibrium_count_mean μ S hp hi hm ht.le
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq mx.aestronglyMeasurable).mpr I), mean]
  simp only [Pi.pow_apply] at *
  have mpos : 0 < m := hm
  field_simp [ht.ne', mpos.ne'] at q ⊢
  nlinarith

/-- Equation (2.2.11) for a genuine equilibrium delayed stream. -/
theorem equilibrium_dispersion_limit (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ)
    (hm : 0 < ∫ x, x ∂μ) (h₂ : Integrable (fun x : ℝ => x^2) μ) :
    Tendsto (fun t : ℝ => variance (fun ω => ((S.epochs ω).count t : ℝ)) P /
      (∫ ω, ((S.epochs ω).count t : ℝ) ∂P)) atTop (𝓝 (variance id μ / (∫ x, x ∂μ)^2)) := by
  let R := EquilibriumInterval.residualLaw μ
  let G := tailMeasure R
  have mass := residual_tail_mass μ hp hi hm h₂
  let : IsFiniteMeasure G := ⟨by change tailMeasure _ univ < ∞; rw [mass]; exact ENNReal.ofReal_lt_top⟩
  have h := ((elementary_renewal_convolution μ hp hi hm G (tailMeasure_nonneg R)).const_mul 2).sub_const 1
  have mean₂ : 0 ≤ ∫ x, x^2 ∂μ := integral_nonneg fun x => sq_nonneg x
  have g : G.real univ = (∫ x, x^2 ∂μ) / (2*∫ x, x ∂μ) := by
    rw [measureReal_def, mass, ENNReal.toReal_ofReal (div_nonneg mean₂ (by positivity))]
  have v := variance_eq_sub ((memLp_two_iff_integrable_sq (μ := μ) measurable_id.aestronglyMeasurable).mpr h₂)
  have limit : 2*(G.real univ * (∫ x, x ∂μ)⁻¹)-1 = variance id μ / (∫ x, x ∂μ)^2 := by
    rw [g, v]
    simp only [Pi.pow_apply, id_eq]
    field_simp [hm.ne']
  rw [limit] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [equilibrium_count_mean μ S hp hi hm ht.le]
  exact (equilibrium_count_variance μ S hp hi hm h₂ ht).symm

end LeanQueueingTheory.ContinuousTime.Renewal

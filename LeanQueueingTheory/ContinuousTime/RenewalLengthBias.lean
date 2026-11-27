import LeanQueueingTheory.ContinuousTime.RenewalCountMeasure

/-! # Length weighting of the ordinary renewal measure

Weighting a renewal epoch by its time sums the lengths of all preceding
gaps. Marking one such gap separates the epochs before and after it. The
identity holds for atomic and nonarithmetic laws alike.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory Set
open scoped MeasureTheory ENNReal

noncomputable def lengthMeasure (M : Measure ℝ) := M.withDensity ENNReal.ofReal
instance (M : Measure ℝ) [SFinite M] : SFinite (lengthMeasure M) :=
  inferInstanceAs (SFinite (M.withDensity _))

theorem length_conv (P Q : Measure ℝ) [SFinite P] [SFinite Q]
    (hp : ∀ᵐ x ∂P, 0 ≤ x) (hq : ∀ᵐ x ∂Q, 0 ≤ x) :
    lengthMeasure (P ∗ Q) = lengthMeasure P ∗ Q + P ∗ lengthMeasure Q := by
  apply Measure.ext_of_lintegral
  intro f hf
  have convEq (A B : Measure ℝ) (g : ℝ → ℝ≥0∞) (mg : Measurable g) :
      (∫⁻ z, g z ∂(A ∗ B)) = ∫⁻ z, g (z.1+z.2) ∂A.prod B := by rw [Measure.conv, lintegral_map mg measurable_add]
  rw [lengthMeasure, lintegral_withDensity_eq_lintegral_mul _ ENNReal.measurable_ofReal hf,
    convEq _ _ _ (ENNReal.measurable_ofReal.mul hf),
    lintegral_add_measure, convEq _ _ _ hf, convEq _ _ _ hf,
    lengthMeasure, lengthMeasure, prod_withDensity_left ENNReal.measurable_ofReal,
    prod_withDensity_right ENNReal.measurable_ofReal]
  have m : Measurable (fun z : ℝ × ℝ => f (z.1+z.2)) := hf.comp measurable_add
  have mf : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal z.1) := by fun_prop
  have ms : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal z.2) := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ mf m, lintegral_withDensity_eq_lintegral_mul _ ms m,
    ← lintegral_add_left (mf.mul m)]
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp, Measure.quasiMeasurePreserving_snd.ae hq]
    with z hz hz'
  change ENNReal.ofReal (z.1+z.2) * f (z.1+z.2) = _
  rw [ENNReal.ofReal_add hz hz', add_mul]
  rfl

theorem length_epoch (μ : Measure ℝ) [IsProbabilityMeasure μ] (hn : ∀ᵐ x ∂μ, 0 ≤ x) (n : ℕ) :
    lengthMeasure (epochWithOrigin μ (n+1)) =
      ((n+1 : ℕ) : ℝ≥0∞) • (lengthMeasure μ ∗ epochWithOrigin μ n) := by
  induction n with
  | zero => simp [epochWithOrigin, epochLaw]
  | succ n ih =>
    have hp := Measure.ae_sum_iff.mp (show ∀ᵐ x ∂Measure.sum (epochWithOrigin μ), 0 ≤ x from visits_nonneg μ hn) (n+1)
    rw [epochWithOrigin_succ μ (n+1), length_conv _ _ hp hn, ih, Measure.conv_smul_left,
      Measure.conv_assoc, ← epochWithOrigin_succ, Measure.conv_comm (epochWithOrigin μ (n+1)) (lengthMeasure μ),
      Nat.cast_add_one (n+1), add_smul, one_smul]

theorem length_visits (μ : Measure ℝ) [IsProbabilityMeasure μ] (hn : ∀ᵐ x ∂μ, 0 ≤ x) :
    lengthMeasure (visits μ) = (lengthMeasure μ ∗ visits μ) ∗ visits μ := by
  ext A hA
  rw [ordered_pair_measure _ _ hA, lengthMeasure, visits, withDensity_sum, Measure.sum_apply _ hA,
    tsum_eq_zero_add' ENNReal.summable, show epochWithOrigin μ 0 = Measure.dirac 0 from rfl,
    dirac_withDensity, ENNReal.ofReal_zero, zero_smul, Measure.coe_zero, Pi.zero_apply, zero_add]
  apply tsum_congr
  intro n
  change lengthMeasure (epochWithOrigin μ (n+1)) A = _
  rw [length_epoch μ hn, Measure.smul_apply, smul_eq_mul]

theorem lengthMeasure_mass (μ : Measure ℝ) (hn : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable (fun x => x) μ) :
    lengthMeasure μ univ = ENNReal.ofReal (∫ x, x ∂μ) := by
  rw [lengthMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hi hn]

end LeanQueueingTheory.ContinuousTime.Renewal

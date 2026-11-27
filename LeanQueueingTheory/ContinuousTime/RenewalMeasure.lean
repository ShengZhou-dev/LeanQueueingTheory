import LeanQueueingTheory.ContinuousTime.RenewalEquation
import LeanQueueingTheory.ContinuousTime.RenewalTransform

/-! # The renewal measure and the interval containing a deterministic time

The origin contributes one visit. A Laplace bound gives local finiteness even
when arbitrarily short gaps are possible. The tail identity counts the unique
interval containing the horizon, with a renewal at the horizon assigned to
the interval that starts there.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal

open MeasureTheory Set Real
open scoped ENNReal MeasureTheory

/-- Law of the sum of the first `n` ordinary gaps, including the empty sum. -/
noncomputable def epochWithOrigin (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => epochLaw μ n

/-- Expected number of renewal epochs in a set, including time zero. -/
noncomputable def visits (μ : Measure ℝ) : Measure ℝ := Measure.sum (epochWithOrigin μ)

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

instance (n : ℕ) : IsProbabilityMeasure (epochWithOrigin μ n) := by
  cases n <;> simp only [epochWithOrigin] <;> infer_instance

instance : SFinite (visits μ) := inferInstanceAs (SFinite (Measure.sum (epochWithOrigin μ)))

theorem epochWithOrigin_succ (n : ℕ) :
    epochWithOrigin μ (n+1) = epochWithOrigin μ n ∗ μ := by
  cases n with
  | zero => simp [epochWithOrigin, epochLaw]
  | succ n => exact Measure.conv_comm μ (epochLaw μ n)

omit [IsProbabilityMeasure μ] in
theorem visits_Iic (t : ℝ) :
    visits μ (Iic t) = (if 0 ≤ t then 1 else 0) + renewalFunction μ t := by
  rw [visits, Measure.sum_apply _ measurableSet_Iic, tsum_eq_zero_add' ENNReal.summable]
  simp [epochWithOrigin, renewalFunction, Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator_apply]

theorem epoch_discount (n : ℕ) (θ : ℝ) :
    (∫⁻ s, discount θ s ∂epochWithOrigin μ n) = gapTransform μ θ ^ n := by
  induction n with
  | zero => simp [epochWithOrigin, discount]
  | succ n ih =>
    rw [epochWithOrigin_succ, Measure.lintegral_conv (measurable_discount θ)]
    have h (x y : ℝ) : discount θ (x+y) = discount θ x * discount θ y := by
      simp [discount, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [h, lintegral_const_mul _ (measurable_discount θ)]
    rw [lintegral_mul_const _ (measurable_discount θ), ih, pow_succ]
    rfl

theorem epoch_cdf_bound (n : ℕ) (t : ℝ) :
    epochWithOrigin μ n (Iic t) ≤ ENNReal.ofReal (exp t) * gapTransform μ 1 ^ n := by
  rw [← lintegral_indicator_one measurableSet_Iic, ← epoch_discount μ,
    ← lintegral_const_mul _ (measurable_discount 1)]
  apply lintegral_mono
  intro x
  by_cases h : x ≤ t
  · simp only [Set.indicator_of_mem (show x ∈ Iic t from h), Pi.one_apply]
    rw [discount, ← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact Real.one_le_exp_iff.mpr (by linarith)
  · simp [Set.indicator_of_notMem (show x ∉ Iic t from h)]

theorem visits_Iic_lt_top (hp : ∀ᵐ x ∂μ, 0 < x) (t : ℝ) :
    visits μ (Iic t) < ∞ := by
  have hq := (gapLST_bounds μ hp (θ := 1) zero_lt_one).2
  have h : gapTransform μ 1 < 1 := by
    rw [gapTransform_eq μ (hp.mono fun _ hx => hx.le) zero_le_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hq
  calc
    _ = ∑' n, epochWithOrigin μ n (Iic t) := Measure.sum_apply _ measurableSet_Iic
    _ ≤ ∑' n, ENNReal.ofReal (exp t) * gapTransform μ 1 ^ n :=
      ENNReal.tsum_le_tsum (fun n => epoch_cdf_bound μ n t)
    _ < ∞ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_geometric_lt_top.mpr h)

/-- The tail reward at age `t-s` of the interval starting at `s`. -/
noncomputable def crossing (μ : Measure ℝ) (t s : ℝ) : ℝ≥0∞ :=
  (Iic t).indicator (fun x => μ (Ioi (t-x))) s

omit [IsProbabilityMeasure μ] in
@[fun_prop] theorem measurable_crossing (t : ℝ) : Measurable (crossing μ t) := by
  have h : Antitone (fun u : ℝ => μ (Ioi u)) :=
    fun _ _ hab => measure_mono (Ioi_subset_Ioi hab)
  exact (h.measurable.comp (measurable_const.sub measurable_id)).indicator measurableSet_Iic

private theorem next_epoch_cdf (n : ℕ) (t : ℝ) :
    epochWithOrigin μ (n+1) (Iic t) =
      ∫⁻ s, μ (Iic (t-s)) ∂epochWithOrigin μ n := by
  rw [epochWithOrigin_succ, Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.prod_apply (measurable_add measurableSet_Iic)]
  apply lintegral_congr
  intro s
  congr 1
  ext x
  change s+x ≤ t ↔ x ≤ t-s
  constructor <;> intro h <;> linarith

theorem epoch_crossing_split (hn : ∀ᵐ x ∂μ, 0 ≤ x) (n : ℕ) (t : ℝ) :
    epochWithOrigin μ n (Iic t) = epochWithOrigin μ (n+1) (Iic t) +
      ∫⁻ s, crossing μ t s ∂epochWithOrigin μ n := by
  have hc : Monotone (fun u : ℝ => μ (Iic u)) := fun _ _ h => measure_mono (Iic_subset_Iic.mpr h)
  have hm : Measurable (fun s : ℝ => μ (Iic (t-s))) := hc.measurable.comp (measurable_const.sub measurable_id)
  rw [next_epoch_cdf, ← lintegral_add_left hm,
    ← lintegral_indicator_one measurableSet_Iic]
  apply lintegral_congr
  intro s
  by_cases hs : s ≤ t
  · simpa [crossing, Set.indicator_of_mem (show s ∈ Iic t from hs)] using
      (measure_add_measure_compl (μ := μ) (s := Iic (t-s)) measurableSet_Iic).symm
  · have hz : μ (Iic (t-s)) = 0 := by
      apply measure_mono_null _ (ae_iff.mp hn)
      intro x hx
      change ¬ 0 ≤ x
      exact not_le.mpr (lt_of_le_of_lt hx (sub_neg.mpr (lt_of_not_ge hs)))
    simp [crossing, Set.indicator_of_notMem (show s ∉ Iic t from hs), hz]

theorem renewal_crossing (hp : ∀ᵐ x ∂μ, 0 < x) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ s, crossing μ t s ∂visits μ) = 1 := by
  let p := fun n => epochWithOrigin μ n (Iic t)
  have finite : (∑' n, p n) < ∞ := by
    simpa only [visits, Measure.sum_apply _ measurableSet_Iic, p] using visits_Iic_lt_top μ hp t
  have tail : (∑' n, p (n+1)) ≠ ∞ := ne_top_of_le_ne_top finite.ne
    (by rw [tsum_eq_zero_add' ENNReal.summable (f := p)]; exact le_add_self)
  have a : (∑' n, p n) = (∑' n, p (n+1)) + ∫⁻ s, crossing μ t s ∂visits μ := by
    rw [visits, lintegral_sum_measure, ← ENNReal.tsum_add]
    exact tsum_congr (fun n => epoch_crossing_split μ (hp.mono fun _ hx => hx.le) n t)
  have h0 : p 0 = 1 := by
    simp [p, epochWithOrigin, Measure.dirac_apply' _ measurableSet_Iic, ht]
  have b := tsum_eq_zero_add' (f := p) ENNReal.summable
  rw [h0, add_comm] at b
  exact (ENNReal.add_right_inj tail).mp (a.symm.trans b)

end LeanQueueingTheory.ContinuousTime.Renewal

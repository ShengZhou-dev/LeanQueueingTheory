import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # The renewal equation for ordinary i.i.d. gaps

Epoch zero is excluded from the count. The renewal function takes extended
nonnegative values so the Tonelli identity does not require local finiteness.
In a lifetime model the common real gap law is supported on nonnegative times.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Distribution of epoch n+1. -/
noncomputable def epochLaw (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => μ
  | n+1 => μ ∗ epochLaw μ n

instance (n : ℕ) : IsProbabilityMeasure (epochLaw μ n) := by
  induction n with
  | zero => exact ‹IsProbabilityMeasure μ›
  | succ n ih => unfold epochLaw; infer_instance

noncomputable def renewalFunction (t : ℝ) : ℝ≥0∞ := ∑' n, epochLaw μ n (Iic t)

theorem successor_cdf (n : ℕ) (t : ℝ) :
    epochLaw μ (n+1) (Iic t) = ∫⁻ u, epochLaw μ n (Iic (t-u)) ∂μ := by
  change (μ ∗ epochLaw μ n) (Iic t) = _
  rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.prod_apply (measurable_add measurableSet_Iic)]
  apply lintegral_congr
  intro u
  congr 1
  ext x
  change (u + x ≤ t) ↔ x ≤ t - u
  constructor <;> intro h <;> linarith

theorem renewal_equation (t : ℝ) :
    renewalFunction μ t = μ (Iic t) + ∫⁻ u, renewalFunction μ (t-u) ∂μ := by
  change (∑' n, epochLaw μ n (Iic t)) = μ (Iic t) + ∫⁻ u, (∑' n, epochLaw μ n (Iic (t-u))) ∂μ
  have hm (n : ℕ) : Measurable (fun u : ℝ => epochLaw μ n (Iic (t-u))) := by
    have h : Monotone (fun x : ℝ => epochLaw μ n (Iic x)) :=
      fun _ _ hxy => measure_mono (Iic_subset_Iic.mpr hxy)
    exact h.measurable.comp (measurable_const.sub measurable_id)
  calc
    _ = epochLaw μ 0 (Iic t) + ∑' n, epochLaw μ (n+1) (Iic t) :=
      tsum_eq_zero_add' ENNReal.summable
    _ = μ (Iic t) + ∑' n, ∫⁻ u, epochLaw μ n (Iic (t-u)) ∂μ :=
      congrArg (μ (Iic t) + ·) (tsum_congr (fun n => successor_cdf μ n t))
    _ = _ := congrArg (μ (Iic t) + ·) (lintegral_tsum (fun n => (hm n).aemeasurable)).symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Partial sums on any i.i.d. gap space realize the convolution powers. -/
theorem epoch_hasLaw (X : ℕ → Ω → ℝ) (hind : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) (n : ℕ) :
    HasLaw (fun ω => ∑ i ∈ Finset.range (n+1), X i ω) (epochLaw μ n) P := by
  induction n with
  | zero => simpa [epochLaw] using hlaw 0
  | succ n ih =>
    have hi := hind.indepFun_finsetSum_of_notMem₀ (fun i => (hlaw i).aemeasurable)
      (Finset.notMem_range_self (n := n+1))
    have he : (∑ i ∈ Finset.range (n+1), X i) = (fun ω => ∑ i ∈ Finset.range (n+1), X i ω) := by
      ext ω
      simp
    rw [he] at hi
    simpa only [epochLaw, Finset.sum_range_succ (f := fun i => X i _) (n+1), add_comm (X (n+1) _)] using
      hi.symm.hasLaw_fun_add (hlaw (n+1)) ih

/-- Expected number of positive-index epochs up to the horizon, including ties. -/
theorem expected_count (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) (t : ℝ) :
    (∫⁻ ω, ∑' n : ℕ, (if (∑ i ∈ Finset.range (n+1), X i ω) ≤ t then 1 else 0 : ℝ≥0∞) ∂P)
      = renewalFunction μ t := by
  let S := fun n : ℕ => fun ω => ∑ i ∈ Finset.range (n+1), X i ω
  have hm (n : ℕ) : Measurable (S n) := Finset.measurable_sum _ (fun i _ => hmeas i)
  change (∫⁻ ω, ∑' n, ((S n ⁻¹' Iic t).indicator (fun _ => 1) ω) ∂P) = _
  rw [lintegral_tsum (fun n => (measurable_const.indicator (hm n measurableSet_Iic)).aemeasurable)]
  apply tsum_congr
  intro n
  rw [lintegral_indicator (hm n measurableSet_Iic)]
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ]
  rw [← Measure.map_apply (hm n) measurableSet_Iic]
  exact congrArg (fun m : Measure ℝ => m (Iic t)) (epoch_hasLaw μ X hind hlaw n).map_eq

end LeanQueueingTheory.ContinuousTime.Renewal

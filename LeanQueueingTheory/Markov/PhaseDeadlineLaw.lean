import LeanQueueingTheory.Markov.PhaseDeadlineEpoch

/-! # A PH renewal count at an independent PH observation time (Theorem 7.11) -/
namespace LeanQueueingTheory.Markov.PhaseType.Deadline
open MeasureTheory ProbabilityTheory Set ContinuousTime ContinuousTime.Renewal

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (R : Representation I) (S : Representation J)

instance lifetime_null_singleton : NullSingletonClass S.lifetime where
  measure_singleton t := withDensity_absolutelyContinuous _ _ (measure_singleton t)

theorem deadline_before_epoch (n : ℕ) :
    ((epochLaw R.lifetime n).prod S.lifetime).real {p : ℝ×ℝ | p.2 < p.1} =
      (countModel R S).pmf.toMeasure.real (Iic n) := by
  let μ := epochLaw R.lifetime n
  let A := {p : ℝ×ℝ | p.2 < p.1}
  have mA : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  let f := A.indicator (fun _ => (1:ℝ))
  have hi : Integrable f (μ.prod S.lifetime) := (integrable_const _).indicator mA
  have h : (∫ p, f p ∂μ.prod S.lifetime) = (μ.prod S.lifetime).real A := integral_indicator_one mA
  change (μ.prod S.lifetime).real A = _
  rw [←h,integral_prod _ hi,cdf_countModel]
  have hs : Integrable S.survival μ := by
    unfold Representation.survival
    exact integrable_finsetSum _ (fun j _ => (integrable_finsetSum _ (fun l _ =>
      exp_integrable_law S (epoch_support R n) j l)).const_mul _)
  change _ = 1 - ∫ t, S.survival t ∂μ
  calc
    _ = ∫ t, 1-S.survival t ∂μ := by
      apply integral_congr_ae
      filter_upwards [epoch_support R n] with t ht
      change (∫ u, (Iio t).indicator (fun _ => (1:ℝ)) u ∂S.lifetime) = _
      apply (integral_indicator_one (μ := S.lifetime) (measurableSet_Iio (a := t))).trans
      rw [measureReal_congr Iio_ae_eq_Iic,←cdf_eq_real,S.lifetime_cdf ht]
    _ = _ := by rw [integral_sub (integrable_const _) hs]; simp

/-- For any realization of the ordinary renewal stream, and any independent
PH observation clock, this identifies the entire law of the actual count. -/
theorem renewal_count_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → Epochs) (hm : ∀ k, Measurable (fun ω => (e ω).time k))
    (X : ℕ → Ω → ℝ) (ind : iIndepFun X P) (gap : ∀ i, HasLaw (X i) R.lifetime P)
    (epoch : ∀ k, (fun ω => (e ω).time k) =ᵐ[P] fun ω => ∑ i ∈ Finset.range (k+1), X i ω)
    (τ : Ω → ℝ) (hτ : Measurable τ) (clockLaw : HasLaw τ S.lifetime P)
    (independent : ∀ k, IndepFun (fun ω => (e ω).time k) τ P) :
    HasLaw (fun ω => (e ω).count (τ ω)) (countModel R S).pmf.toMeasure P := by
  have hc := Epochs.measurable_count hm hτ
  refine ⟨hc.aemeasurable,Measure.ext_of_Iic _ _ (fun k => ?_)⟩
  have he := (epoch_hasLaw R.lifetime X ind gap k).congr (epoch k)
  have hj := (independent k).hasLaw_prod he clockLaw
  have m : MeasurableSet {p : ℝ×ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  rw [←ofReal_measureReal,← ofReal_measureReal (μ := (countModel R S).pmf.toMeasure)]
  congr 1
  rw [map_measureReal_apply hc measurableSet_Iic,←deadline_before_epoch]
  have obs : (fun ω => (e ω).count (τ ω)) ⁻¹' Iic k = {ω | τ ω < (e ω).time k} :=
    Set.ext fun ω => (e ω).count_le (τ ω) k
  rw [obs]
  exact hj.measureReal_eq (p := fun p : ℝ×ℝ => p.2 < p.1) m

end LeanQueueingTheory.Markov.PhaseType.Deadline

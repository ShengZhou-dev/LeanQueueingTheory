import LeanQueueingTheory.Queue.VacationPalmWait
import LeanQueueingTheory.Markov.ResidualDriftMoment

/-! # First moment of each admitted customer's waiting-time measure -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory ProbabilityTheory Set Matrix Markov ConservativeGenerator BatchAdmission Stage
open scoped ENNReal NNReal MeasureTheory
set_option backward.isDefEq.respectTransparency false

theorem first_smul (c : ℝ≥0∞) (ν : Measure ℝ≥0) : firstMoment (c • ν)=c*firstMoment ν := by
  simp [firstMoment,lintegral_smul_measure]

theorem first_sum {J : Type*} (s : Finset J) (ν : J → Measure ℝ≥0) :
    firstMoment (∑ j ∈ s,ν j)=∑ j ∈ s,firstMoment (ν j) := by simp [firstMoment,lintegral_finsetSum_measure]

theorem first_conv (R B : Measure ℝ≥0) [SFinite R] [IsProbabilityMeasure B] :
    firstMoment (R ∗ B)=firstMoment R+R univ*firstMoment B := by
  rw [firstMoment,Measure.conv,lintegral_map (by fun_prop) (by fun_prop)]
  simp only [ENNReal.coe_add]
  rw [lintegral_prod _ (by fun_prop)]
  simp only [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  rw [lintegral_add_right _ measurable_const,lintegral_const,mul_comm]
  rfl

noncomputable def periodMean (D : PeriodLaw) := ∫ t,t ∂D.law

theorem mean_nonneg (D : PeriodLaw) : 0≤periodMean D := integral_nonneg_of_ae D.supported

theorem positive_mean (D : PeriodLaw) :
    Integrable (fun x : ℝ≥0 => (x:ℝ)) (positiveDuration D) ∧
      StationaryWorkload.mean (positiveDuration D)=periodMean D := by
  have eq : (fun x : ℝ => (x.toNNReal:ℝ))=ᵐ[D.law] id := D.supported.mono fun t ht => Real.coe_toNNReal _ ht
  constructor
  · rw [positiveDuration,integrable_map_measure (by fun_prop) (by fun_prop)]
    exact D.finiteMean.congr eq.symm
  · rw [StationaryWorkload.mean,positiveDuration,integral_map (by fun_prop) (by fun_prop)]
    exact integral_congr_ae eq

theorem moment_real (B : Measure ℝ≥0) (h : Integrable (fun x : ℝ≥0 => (x:ℝ)) B) :
    firstMoment B=ENNReal.ofReal (StationaryWorkload.mean B) := by
  rw [StationaryWorkload.mean,ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun x => x.coe_nonneg)]
  simp [firstMoment]

theorem services_mean (D : PeriodLaw) (n : ℕ) :
    firstMoment (Probability.RandomCountSum.sums (positiveDuration D) n)=(n:ℝ≥0∞)*ENNReal.ofReal (periodMean D) := by
  obtain ⟨hi,hm⟩:=BatchDurations.fixed_mean (positiveDuration D) n (positive_mean D).1
  rw [moment_real _ hi,hm,(positive_mean D).2,ENNReal.ofReal_mul (Nat.cast_nonneg n),ENNReal.ofReal_natCast]

theorem wait_from_mean (D : Periods) (m : Stage) (n l : ℕ) (R : Measure ℝ≥0) [IsFiniteMeasure R] :
    firstMoment (waitFrom D m n l R)=firstMoment R+
      R univ*((if needsSetup m then ENNReal.ofReal (periodMean D.setup) else 0)+
      (ahead m n+l:ℕ)*ENNReal.ofReal (periodMean D.service)) := by
  have mass (B : Measure ℝ≥0) [IsProbabilityMeasure B] : (R ∗ B) univ=R univ := by
    rw [←laplace_zero,laplace_conv,laplace_zero,laplace_zero,show B univ=1 from measure_univ,mul_one]
  unfold waitFrom
  split <;> rw [first_conv,first_conv,services_mean,mass]
  · rw [moment_real _ (positive_mean D.setup).1,(positive_mean D.setup).2]; ring
  · simp [firstMoment,zero_add]

end LeanQueueingTheory.Queue.VacationBoundary

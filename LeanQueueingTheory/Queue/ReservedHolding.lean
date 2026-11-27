import LeanQueueingTheory.Queue.ReservedPerformance
import LeanQueueingTheory.Markov.LevelMoments
import LeanQueueingTheory.Queue.ThresholdWaiting

/-! # Expected customer waiting on an actual exponential holding clock -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open Markov QuasiBirthDeath RandomMapChain MeasureTheory ProbabilityTheory Set ThresholdPolicy
open scoped NNReal ENNReal

/-- The expected duration accumulated with arbitrary nonnegative slot
counts on an independent Poisson clock. Counts can already include the
indicator that the current empty-to-empty cycle is still in progress. -/
theorem exponential_holding (v : ℝ≥0) (hv : 0<v) (f : ℕ → ℝ≥0∞) :
    letI := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hv)
    letI : IsProbabilityMeasure (exponentialGap v) := Measure.isProbabilityMeasure_map
      (by fun_prop : AEMeasurable Real.toNNReal (expMeasure (v:ℝ)))
    (∫⁻ w : ℕ → ℝ≥0,∑' n,f n*(w n:ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => exponentialGap v))=
      ∑' n,f n/(v:ℝ≥0∞) := by
  let := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hv)
  let : IsProbabilityMeasure (exponentialGap v) := Measure.isProbabilityMeasure_map
    (by fun_prop : AEMeasurable Real.toNNReal (expMeasure (v:ℝ)))
  have mean:=exponential_gap_mean (NNReal.coe_pos.mpr hv)
  have mg : (∫⁻ x : ℝ≥0,(x:ℝ≥0∞) ∂exponentialGap v)=(v:ℝ≥0∞)⁻¹ := by
    have id:=ofReal_integral_eq_lintegral_ofReal mean.1 (ae_of_all _ fun x => x.coe_nonneg)
    change ENNReal.ofReal (StationaryWorkload.mean (exponentialGap v))=_ at id
    rw [mean.2] at id
    simpa [ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.mpr hv)] using id.symm
  rw [lintegral_tsum (fun n => (show Measurable (fun w : ℕ → ℝ≥0 => f n*(w n:ℝ≥0∞)) by fun_prop).aemeasurable)]
  apply tsum_congr; intro n
  rw [lintegral_const_mul _ (by fun_prop : Measurable (fun w : ℕ → ℝ≥0 => (w n:ℝ≥0∞)))]
  have law:=(measurePreserving_eval_infinitePi (fun _ : ℕ => exponentialGap (v:ℝ)) n).hasLaw
  rw [law.lintegral_comp (f := fun x : ℝ≥0 => (x:ℝ≥0∞)) (by fun_prop),mg,div_eq_mul_inv]

theorem finite_waiting {s : ℕ} (P : Pool s) (m : ℕ) (borrow : Bool) (hm : m≤s)
    (π : Measure (ReservedState s)) [IsProbabilityMeasure π] (inv : (P.policyStrip m borrow).events.kernel.Invariant π) :
    Integrable (fun x : ReservedState s => (waitingPopulation x:ℝ)) π := by
  let Q:=P.policyStrip m borrow
  let V:=P.reservedStrip m
  have load:=(P.policy_stability m borrow hm).mp ⟨π,inferInstance,fun t => Uniformization.invariant _ inv _⟩
  obtain ⟨g,eg⟩:=V.corrected_of_harmonic _ (P.phaseProb_total hm) (P.phase_stationary m hm)
    (harmonic_attractor _ V.background_nonneg V.background_rows 0 (P.background_reaches_zero m))
  let δ:=dotProduct (P.phaseProb m) V.drift
  have neg : δ<0 := by
    have h:=P.threshold m hm
    change (P.events.speed:ℝ)*δ=_ at h
    have lt:=(div_lt_iff₀ (NNReal.coe_pos.mpr P.delay_pos)).mp load
    by_contra! no; nlinarith only [h,mul_nonneg P.events.speed.coe_nonneg no,lt]
  have tail : Integrable (fun x : ReservedState s => (Strip.tailIndex x:ℝ)) π := by
    simpa only [pow_one] using Q.level_moments g eg neg _ (P.policy_drain m borrow) π inv 1
  apply ((integrable_const (s:ℝ)).add tail).mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ (fun x => ?_))
  change ‖(waitingPopulation x:ℝ)‖≤s+(Strip.tailIndex x:ℝ)
  rw [Real.norm_natCast,←Nat.cast_add]
  apply Nat.cast_le.mpr
  cases x with
  | inl x => change x.1.val-(s-x.2.val)≤s+0; omega
  | inr x => exact Nat.sub_le ..

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool

import LeanQueueingTheory.Queue.StandbyDelay
import LeanQueueingTheory.Queue.VacationExtraMean
import LeanQueueingTheory.Probability.MixedPoisson

/-! # Busy-start sampling across independent vacations and standby

A customer arriving in standby starts with one customer. A vacation contributes
the arrivals during its duration, but an empty return does not start service.
These two alternatives give the busy-start Palm distribution directly. -/
namespace LeanQueueingTheory.Queue.VacationWorkload
open MeasureTheory ProbabilityTheory Set Real StationaryWorkload
open LeanQueueingTheory.Probability.Randomization VacationEmbedded
open scoped NNReal ENNReal
variable (V : Measure ℝ≥0) [IsProbabilityMeasure V] (r u p : ℝ≥0)

noncomputable def wakeCounts : Measure ℕ :=
  (r*p) • Measure.dirac 1 + u • (arrivals r ∘ₘ V)

instance : IsFiniteMeasure (wakeCounts V r u p) := by unfold wakeCounts; infer_instance

noncomputable def busyStarts := ProbabilityTheory.cond (wakeCounts V r u p) (Ioi 0)

theorem busy_probability (h : wakeCounts V r u p (Ioi 0) ≠ 0) :
    IsProbabilityMeasure (busyStarts V r u p) :=
  cond_isProbabilityMeasure_of_finite h (measure_ne_top _ _)

omit [IsProbabilityMeasure V] in
theorem busy_positive : ∀ᵐ n ∂busyStarts V r u p, n ≠ 0 :=
  ae_cond_of_forall_mem measurableSet_Ioi fun _ h => h.ne'

omit [IsProbabilityMeasure V] in
theorem busy_integrable {f : ℕ → ℝ} (h : wakeCounts V r u p (Ioi 0) ≠ 0)
    (hf : Integrable f (arrivals r ∘ₘ V)) : Integrable f (busyStarts V r u p) := by
  have hh : Integrable f (wakeCounts V r u p) :=
    (integrable_dirac (by simp)).smul_measure_nnreal.add_measure hf.smul_measure_nnreal
  exact hh.restrict.smul_measure (ENNReal.inv_ne_top.mpr h)

theorem busy_statistic {f : ℕ → ℝ} (h : wakeCounts V r u p (Ioi 0) ≠ 0)
    (hf : Integrable f (arrivals r ∘ₘ V)) (h₀ : f 0 = 0) :
    (wakeCounts V r u p).real (Ioi 0) * (∫ n, f n ∂busyStarts V r u p) =
      (r:ℝ)*p*f 1 + (u:ℝ)*(∫ n, f n ∂(arrivals r ∘ₘ V)) := by
  let M := wakeCounts V r u p
  have ht : M.real (Ioi 0) ≠ 0 := (ENNReal.toReal_pos h (measure_ne_top _ _)).ne'
  have eq : (Ioi (0:ℕ)).indicator f = f := by
    ext n
    cases n <;> simp [h₀]
  rw [busyStarts,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    ←integral_indicator measurableSet_Ioi,eq]
  change M.real (Ioi 0) * ((M.real (Ioi 0))⁻¹ * ∫ n, f n ∂M) = _
  rw [←mul_assoc,mul_inv_cancel₀ ht,one_mul]
  unfold M wakeCounts
  rw [integral_add_measure (integrable_dirac (by simp)).smul_measure_nnreal hf.smul_measure_nnreal,
    integral_smul_nnreal_measure,integral_smul_nnreal_measure,integral_dirac]
  rfl

theorem busy_intensity (hr : 0 < r) (hv : Integrable (fun v : ℝ≥0 => (v:ℝ)) V)
    (hd : 0 < (p:ℝ)+(u:ℝ)*mean V) : wakeCounts V r u p (Ioi 0) ≠ 0 := by
  intro hz
  let f := fun n : ℕ => (n:ℝ)
  have eq : (Ioi (0:ℕ)).indicator f = f := by ext n; cases n <;> simp [f]
  have hzero : (∫ n, f n ∂wakeCounts V r u p) = 0 := by
    rw [←eq, integral_indicator measurableSet_Ioi, setIntegral_measure_zero _ hz]
  have hh := integrable_service_count V r hv
  unfold wakeCounts at hzero
  rw [integral_add_measure (integrable_dirac (by simp)).smul_measure_nnreal hh.smul_measure_nnreal,
    integral_smul_nnreal_measure,integral_smul_nnreal_measure,integral_dirac] at hzero
  change (r*p:ℝ≥0).val * (1:ℕ) + (u:ℝ)*(∫ n : ℕ, (n:ℝ) ∂(arrivals r ∘ₘ V)) = 0 at hzero
  rw [service_count_mean V r hv] at hzero
  simp only [Nat.cast_one,mul_one] at hzero
  exact (mul_pos (show 0<(r:ℝ) from hr) hd).ne' (by dsimp [mean] at *; linarith only [hzero,
    show (r:ℝ)*(p+(u:ℝ)*(∫ v : ℝ≥0, (v:ℝ) ∂V)) = r*p+u*((r:ℝ)*(∫ v : ℝ≥0, (v:ℝ) ∂V)) by ring])

theorem busy_mean (h : wakeCounts V r u p (Ioi 0) ≠ 0) (hv : Integrable (fun v : ℝ≥0 => (v:ℝ)) V) :
    (wakeCounts V r u p).real (Ioi 0) * (∫ n : ℕ, (n:ℝ) ∂busyStarts V r u p) =
      (r:ℝ)*(p+(u:ℝ)*mean V) := by
  rw [busy_statistic V r u p h (integrable_service_count V r hv) (by simp),service_count_mean V r hv]
  simp only [Nat.cast_one,mul_one,mean]
  ring

theorem busy_pgf (h : wakeCounts V r u p (Ioi 0) ≠ 0) {z : ℝ} (hz : z ∈ Icc 0 1) :
    (wakeCounts V r u p).real (Ioi 0) * (1-G (busyStarts V r u p) z) =
      (r:ℝ)*p*(1-z)+(u:ℝ)*(1-lst V ((r:ℝ)*(1-z))) := by
  let := busy_probability V r u p h
  have hpow (M : Measure ℕ) [IsProbabilityMeasure M] : Integrable (fun n : ℕ => z^n) M :=
    integral_power M measurable_id hz
  have hsub (M : Measure ℕ) [IsProbabilityMeasure M] : (∫ n : ℕ, 1-z^n ∂M) = 1-G M z := by
    rw [integral_sub (integrable_const _) (hpow M)]
    simp [G]
  have hh := busy_statistic V r u p (f := fun n => 1-z^n) h ((integrable_const _).sub (hpow _)) (by simp)
  rw [hsub,hsub] at hh
  simp only [pow_one] at hh
  rw [hh,G,service_pgf V r hz]
  simp [lst,neg_mul]

end LeanQueueingTheory.Queue.VacationWorkload

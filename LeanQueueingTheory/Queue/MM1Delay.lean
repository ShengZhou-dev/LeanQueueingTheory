import LeanQueueingTheory.Queue.MM1
import LeanQueueingTheory.Probability.GeometricProperties
import LeanQueueingTheory.Probability.MixedPoisson

/-! # FCFS M/M/1 stationary delay tails
A customer arriving to n jobs waits for n potential exponential completions and
leaves at completion n+1. The independent future service clock has Poisson
counts. This includes the waiting-time atom at zero.
-/
namespace LeanQueueingTheory.MM1
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem stationary_tail (r : Rates) (k : ℕ) : (distribution r).real (Ici k) = r.rho^k :=
  Probability.Geometric.failures_survival ⟨r.rho,r.rho_nonneg,r.rho_lt_one⟩ k

noncomputable def clock (r : Rates) (t : ℝ≥0) : ℝ≥0 := ⟨r.service,r.service_pos.le⟩*t

/-- The tagged customer is still present when there have been at most n
potential completions; it is still waiting when there have been fewer than n. -/
theorem clock_tail (r : Rates) (t : ℝ≥0) (k : ℕ) :
    ((poissonMeasure (clock r t)).prod (distribution r)).real {z : ℕ × ℕ | z.1 + k ≤ z.2} =
      r.rho^k * Real.exp (-(r.service-r.arrival)*(t : ℝ)) := by
  let E : Set (ℕ × ℕ) := {z | z.1+k ≤ z.2}
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hf : Measurable (fun n : ℕ => distribution r (Ici (n+k))) := Measurable.of_discrete
  calc
    _ = (∫⁻ n, distribution r (Ici (n+k)) ∂poissonMeasure (clock r t)).toReal := by
      rw [measureReal_def,Measure.prod_apply hE]
      rfl
    _ = ∫ n, (distribution r).real (Ici (n+k)) ∂poissonMeasure (clock r t) :=
      (integral_toReal hf.aemeasurable (ae_of_all _ (fun _ => (measure_lt_top ..)))).symm
    _ = _ := by
      simp_rw [stationary_tail,pow_add,integral_mul_const,Probability.Randomization.poisson_pgf]
      rw [mul_comm (Real.exp _)]
      congr 2
      change r.service * (t : ℝ) * (r.rho-1) = _
      unfold Rates.rho
      field_simp [r.service_pos.ne']
      ring

theorem sojourn_tail (r : Rates) (t : ℝ≥0) :
    ((poissonMeasure (clock r t)).prod (distribution r)).real {z : ℕ × ℕ | z.1 ≤ z.2} =
      Real.exp (-(r.service-r.arrival)*(t : ℝ)) := by simpa using clock_tail r t 0

theorem waiting_tail (r : Rates) (t : ℝ≥0) :
    ((poissonMeasure (clock r t)).prod (distribution r)).real {z : ℕ × ℕ | z.1 < z.2} =
      r.rho * Real.exp (-(r.service-r.arrival)*(t : ℝ)) := by simpa using clock_tail r t 1

end LeanQueueingTheory.MM1

import LeanQueueingTheory.Queue.VacationPolicies

/-! # Empty returns and the initial count of a new busy period -/
namespace LeanQueueingTheory.Queue.VacationWorkload
open MeasureTheory ProbabilityTheory Set StationaryWorkload VacationEmbedded
open Probability.Randomization
open scoped NNReal ENNReal
variable (V : Measure ℝ≥0) [IsProbabilityMeasure V] (r : ℝ≥0)

theorem zero_probability : (arrivals r ∘ₘ V).real {0} = lst V r := by
  have e := service_pgf V r (z := 0) (by constructor <;> norm_num)
  have ind : (fun n : ℕ => (0:ℝ)^n) = ({0}: Set ℕ).indicator (fun _ => (1:ℝ)) := by
    ext n; cases n <;> simp
  rw [ind,integral_indicator_const _ (measurableSet_singleton _)] at e
  simpa [lst] using e

theorem active_mass : (wakeCounts V r 1 0).real (Ioi 0) = 1-lst V r := by
  have e : Ioi (0:ℕ) = ({0}:Set ℕ)ᶜ := by ext n; simp [Nat.pos_iff_ne_zero]
  simp [wakeCounts,e,probReal_compl_eq_one_sub (measurableSet_singleton (0:ℕ)),zero_probability]

theorem repeated_initial_mass (j : ℕ) :
    (busyStarts V r 1 0).real {j+1} = (arrivals r ∘ₘ V).real {j+1}/(1-lst V r) := by
  rw [busyStarts,measureReal_def,cond_apply measurableSet_Ioi,
    show Ioi (0:ℕ) ∩ {j+1} = {j+1} from inter_eq_right.mpr (singleton_subset_iff.mpr (Nat.succ_pos j)),ENNReal.toReal_mul,ENNReal.toReal_inv]
  change ((wakeCounts V r 1 0).real (Ioi 0))⁻¹ * (wakeCounts V r 1 0).real {j+1} = _
  rw [active_mass]
  simp [wakeCounts,div_eq_mul_inv,mul_comm]

theorem repeated_initial_pgf (h : wakeCounts V r 1 0 (Ioi 0) ≠ 0) {z : ℝ} (hz : z ∈ Icc 0 1) :
    G (busyStarts V r 1 0) z = (lst V ((r:ℝ)*(1-z))-lst V r)/(1-lst V r) := by
  have eq := busy_pgf V r 1 0 h hz
  have pos := ENNReal.toReal_pos h (measure_ne_top _ _)
  change 0<(wakeCounts V r 1 0).real (Ioi 0) at pos
  rw [active_mass] at pos eq
  simp only [NNReal.coe_zero,mul_zero,zero_mul,zero_add,NNReal.coe_one,one_mul] at eq
  apply (eq_div_iff pos.ne').mpr
  linarith only [eq,show (1-lst V r)*(1-G (busyStarts V r 1 0) z) =
    1-lst V r-G (busyStarts V r 1 0) z*(1-lst V r) by ring]

theorem threshold_one_counterexample :
    let V₁ := expMeasure 1
    (∫ n : ℕ, (n:ℝ) ∂VacationBacklog.extra (Measure.dirac 1)) = 0 ∧
    ((∫ v : ℝ, v^2 ∂V₁)/(2*∫ v : ℝ, v ∂V₁)) = 1 := by
  intro V₁
  refine ⟨ThresholdPolicy.mean_at_one,?_⟩
  rw [show V₁ = expMeasure 1 from rfl,Probability.Exponential.secondMoment (by norm_num),
    Probability.Exponential.mean (by norm_num)]
  norm_num

end LeanQueueingTheory.Queue.VacationWorkload

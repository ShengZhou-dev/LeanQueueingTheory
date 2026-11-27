import LeanQueueingTheory.Queue.BusyServiceLaw
import LeanQueueingTheory.Queue.RandomServiceCycles

/-! # Distribution of the time to empty from several original customers -/
namespace LeanQueueingTheory.Queue.BusyService
open MeasureTheory ProbabilityTheory Set Probability
open scoped NNReal

variable (B : Measure ℝ≥0) [IsProbabilityMeasure B] (r : ℝ≥0)
noncomputable def busyLaw (i : ℕ) : Measure ℝ≥0 := (inputs (marks B r)).map (duration i)
instance (i : ℕ) : IsProbabilityMeasure (busyLaw B r i) := Measure.isProbabilityMeasure_map (measurable_duration i).aemeasurable

theorem convolution (hm : Integrable (fun t : ℝ≥0 => (t:ℝ)) B) (stable : (r:ℝ)*(∫ t : ℝ≥0,(t:ℝ) ∂B)<1) (i : ℕ) :
    let D:=busyLaw B r 1
    (busyLaw B r i).map NNReal.toReal=
      (Measure.pi (fun _ : Fin i => D)).map (fun a => ∑ j,(a j:ℝ)) := by
  intro D
  let P:=busyLaw B r i
  let J:=Measure.pi (fun _ : Fin i => D)
  let sum (w : Fin i → ℝ≥0):=∑ j,(w j:ℝ)
  have ms : Measurable sum := Finset.measurable_fun_sum _ (fun j _ => NNReal.continuous_coe.measurable.comp (measurable_pi_apply j))
  let : IsProbabilityMeasure (P.map NNReal.toReal) := Measure.isProbabilityMeasure_map NNReal.continuous_coe.measurable.aemeasurable
  let : IsProbabilityMeasure (J.map sum) := Measure.isProbabilityMeasure_map ms.aemeasurable
  apply LaplaceUniqueness.ext
  · exact (ae_map_iff NNReal.continuous_coe.measurable.aemeasurable measurableSet_Ici).mpr (ae_of_all _ NNReal.coe_nonneg)
  · exact (ae_map_iff ms.aemeasurable measurableSet_Ici).mpr (ae_of_all _ fun w => Finset.sum_nonneg (fun j _ => (w j).coe_nonneg))
  · intro n
    rw [integral_map NNReal.continuous_coe.measurable.aemeasurable (by fun_prop),integral_map ms.aemeasurable (by fun_prop)]
    change (∫ x : ℝ≥0,Real.exp (-((n:ℝ)*x)) ∂busyLaw B r i)=
      ∫ a : Fin i → ℝ≥0,Real.exp (-((n:ℝ)*∑ j,(a j:ℝ))) ∂Measure.pi (fun _ => D)
    simp only [←neg_mul,RandomServiceCycles.subtree_sum D n i]
    have eq (k : ℕ) : (∫ x : ℝ≥0,Real.exp (-(n:ℝ)*x) ∂busyLaw B r k)=transform (marks B r) n k := by
      rw [busyLaw,integral_map (measurable_duration k).aemeasurable (by fun_prop)]; simp [transform]
    change _=(∫ x : ℝ≥0,Real.exp (-(n:ℝ)*x) ∂busyLaw B r 1)^i
    rw [eq,eq]; exact (transforms B r hm stable n).2 i

/-- With unit deterministic services and no new customers, one service
and two services have different Laplace transforms at one. -/
theorem two_customers_differ :
    transform (marks (Measure.dirac (1:ℝ≥0)) 0) 1 2 ≠ transform (marks (Measure.dirac (1:ℝ≥0)) 0) 1 1 := by
  let B:=Measure.dirac (1:ℝ≥0)
  have hm : Integrable (fun t : ℝ≥0 => (t:ℝ)) B := integrable_dirac (by simp)
  have h:=transforms B 0 hm (by simp) 1
  have eq : transform (marks B 0) 1 1=Real.exp (-1) := by simpa [B] using h.1
  rw [h.2 2,eq,←Real.exp_nat_mul]; intro e
  have := Real.exp_injective e
  norm_num at this

end LeanQueueingTheory.Queue.BusyService

import LeanQueueingTheory.Markov.EventDrift
import LeanQueueingTheory.Probability.MixedPoisson

/-! # Testing stationarity with integrable functions of a labeled population chain -/
namespace LeanQueueingTheory.Markov.BoundedEvents
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
variable {E L : Type*} [Fintype L] [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
variable (J : BoundedEvents E L)

theorem integral_mean (f : E → ℝ) (i : E) : ∫ j,f j ∂J.kernel i=J.mean f i := by
  classical
  let : MeasurableSpace (Option L) := ⊤
  let : MeasurableSingletonClass (Option L) := ⟨fun _ => trivial⟩
  change (∫ j, _ ∂((J.labels i).map (J.target i)).toMeasure) = _
  rw [←PMF.toMeasure_map _ _ Measurable.of_discrete,integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable,PMF.integral_eq_sum,mean]
  apply Finset.sum_congr rfl; intro l _
  change ((J.intensity i l/J.speed:ℝ≥0):ℝ≥0∞).toReal*f (J.target i l)=_
  rw [ENNReal.coe_toReal,NNReal.coe_div]; ring

theorem invariant_test (π : Measure E) [IsProbabilityMeasure π] (inv : J.kernel.Invariant π)
    (f : E → ℝ) (hf : Integrable f π) : ∫ i,J.generator f i ∂π=0 := by
  have h : Integrable f (J.kernel ∘ₘ π) := inv.symm ▸ hf
  have hmean : Integrable (J.mean f) π := by
    rw [Measure.comp_eq_comp_const_apply] at h
    simpa only [J.integral_mean,Kernel.const_apply] using h.integral_comp
  have eq := Probability.Randomization.expectation π J.kernel h
  change J.kernel ∘ₘ π=π at inv
  simp only [inv,J.integral_mean] at eq
  simp only [←J.mean_generator,integral_const_mul,integral_sub hmean hf,←eq,sub_self,mul_zero]

/-- A normalized row that annihilates the generator gives a calendar-time
stationary probability with those exact atoms. -/
theorem finite_stationary_of_tests [Fintype E] (w : E → ℝ) (nn : ∀ x,0≤w x) (unit : ∑ x,w x=1)
    (test : ∀ f : E → ℝ,∑ x,w x*J.generator f x=0) :
    ∃ π : Measure E,IsProbabilityMeasure π ∧ J.kernel.Invariant π ∧
      (∀ t,(Uniformization.transition J.kernel J.speed t).Invariant π) ∧ ∀ x,π.real {x}=w x := by
  classical
  have bal (j : E) : HasSum (fun i => w i*(J.kernel i).real {j}) (w j) := by
    let f : E → ℝ:=({j} : Set E).indicator (fun _ => 1)
    have at_j (i : E) : J.mean f i=(J.kernel i).real {j} := by
      rw [←J.integral_mean]; unfold f; rw [integral_indicator (measurableSet_singleton j),setIntegral_const]; simp
    have tested:=test f
    simp only [←J.mean_generator,at_j,show ∀ i,w i*((J.speed:ℝ)*((J.kernel i).real {j}-f i))=
      (J.speed:ℝ)*(w i*(J.kernel i).real {j}-w i*f i) by intro i; ring,←Finset.mul_sum,Finset.sum_sub_distrib] at tested
    have eq:=sub_eq_zero.mp ((mul_eq_zero.mp tested).resolve_left (NNReal.coe_pos.mpr J.positive).ne')
    have atom : ∑ i,w i*f i=w j := by simp only [f,Set.indicator_apply,Set.mem_singleton_iff,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [←atom,←eq]; exact hasSum_fintype _
  obtain ⟨π,prob,inv,atoms⟩:=StationaryLimit.measure_of_balance J.kernel w nn (unit ▸ hasSum_fintype _) bal
  let :=prob
  exact ⟨π,prob,inv,fun t => Uniformization.invariant J.kernel inv _,atoms⟩

end LeanQueueingTheory.Markov.BoundedEvents

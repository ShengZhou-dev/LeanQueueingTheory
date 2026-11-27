import LeanQueueingTheory.Queue.MultiplexerWaiting

/-! # Palm sampling for offered and admitted cells -/
namespace LeanQueueingTheory.Queue.StatisticalMultiplexer
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
variable {E : Type*} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
noncomputable def sampled (π : Measure E) (r : E → ℝ≥0) (s : Set E) :=
  (ProbabilityTheory.cond (π.prod volume) (offers r s)).fst

theorem sampled_one (π : Measure E) [IsProbabilityMeasure π] (r : E → ℝ≥0) (s : Set E)
    [DecidablePred (·∈s)] (x : E) : sampled π r s {x}=
    (if x∈s then π {x}*(r x:ℝ≥0∞) else 0)/(∑ j,if j∈s then π {j}*(r j:ℝ≥0∞) else 0) := by
  classical
  rw [sampled,Measure.fst_apply (measurableSet_singleton _),cond_apply (offers_meas r s)]
  have e : offers r s ∩ Prod.fst ⁻¹' {x}=(if x∈s then ({x}:Set E) ×ˢ Ioc 0 (r x:ℝ) else ∅) := by
    by_cases h : x∈s
    · rw [if_pos h]; ext ⟨y,u⟩; by_cases z : y=x <;> simp [offers,z,h]
    · rw [if_neg h]; ext ⟨y,u⟩; by_cases z : y=x <;> simp [offers,z,h]
  rw [e,offered_mass]
  by_cases h : x∈s <;> simp [h,Measure.prod_prod,Real.volume_Ioc,div_eq_mul_inv,mul_comm]

theorem sampled_mean (π : Measure E) [IsProbabilityMeasure π] (r : E → ℝ≥0) (s : Set E)
    [DecidablePred (·∈s)] (f : E → ℝ) :
    (∫ x,f x ∂sampled π r s)=(∑ x,if x∈s then π.real {x}*(r x:ℝ)*f x else 0)/
      (∑ x,if x∈s then π.real {x}*(r x:ℝ) else 0) := by
  classical
  have fin (i : E) : (if i∈s then π {i}*(r i:ℝ≥0∞) else 0)≠⊤ := by split <;> finiteness
  let μ:=sampled π r s
  let : IsFiniteMeasure μ := by dsimp [μ,sampled]; infer_instance
  rw [integral_fintype (μ := μ) .of_finite,Finset.sum_div]
  have real (i : E) : (if i∈s then π {i}*(r i:ℝ≥0∞) else 0).toReal=if i∈s then π.real {i}*(r i:ℝ) else 0 := by
    by_cases h : i∈s <;> simp [h,measureReal_def]
  apply Finset.sum_congr rfl; intro i _
  simp only [μ,measureReal_def,sampled_one,ENNReal.toReal_div,ENNReal.toReal_sum (fun j _ => fin j),real,smul_eq_mul]
  by_cases h : i∈s <;> simp [h] ; ring

end LeanQueueingTheory.Queue.StatisticalMultiplexer

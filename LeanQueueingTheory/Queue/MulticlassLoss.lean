import LeanQueueingTheory.Network.ProductBalance

/-! # Multiclass Markovian loss systems (§4.3.1)
Each accepted customer takes one server for an exponential time with its class
rate. Conditioning independent Poisson populations on a shared capacity gives
the joint loss-system balance law and Erlang B at the sum of offered loads.
-/
namespace LeanQueueingTheory.Queue.MulticlassLoss
open MeasureTheory ProbabilityTheory Set Network
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

def total (n : I → ℕ) := ∑ i, n i
omit [DecidableEq I] in
private theorem measurable_total : Measurable (total : (I → ℕ) → ℕ) := by unfold total; fun_prop

noncomputable def offered (a : I → ℝ≥0) := Measure.pi (fun i => poissonMeasure (a i))
instance (a : I → ℝ≥0) : IsProbabilityMeasure (offered a) := by unfold offered; infer_instance

omit [DecidableEq I] in
theorem sum_offered (a : I → ℝ≥0) : HasLaw total (poissonMeasure (∑ i, a i)) (offered a) := by
  let X := fun i (n : I → ℕ) => n i
  have h := Probability.Poisson.hasLaw_finset_sum Finset.univ X a
    (iIndepFun_pi (μ := fun i => poissonMeasure (a i)) (fun _ => measurable_id.aemeasurable))
    (fun i => measurable_pi_apply i) (fun i => (measurePreserving_eval (fun j => poissonMeasure (a j)) i).hasLaw)
  convert h using 1
  · ext n
    simp [total,X]
  · rfl

noncomputable def law (a : I → ℝ≥0) (s : ℕ) := cond (offered a) (total ⁻¹' Iic s)
omit [DecidableEq I] in
private theorem cutoff (a : I → ℝ≥0) (s : ℕ) :
    offered a (total ⁻¹' Iic s) = poissonMeasure (∑ i, a i) (Iic s) :=
  ((Measure.map_apply measurable_total measurableSet_Iic).symm.trans
    (congrArg (· (Iic s)) (sum_offered a).map_eq))

instance (a : I → ℝ≥0) (s : ℕ) : IsProbabilityMeasure (law a s) :=
  cond_isProbabilityMeasure ((cutoff a s) ▸ ErlangLoss.truncation_ne_zero _ _)

omit [DecidableEq I] in
theorem total_law (a : I → ℝ≥0) (s : ℕ) : HasLaw total (ErlangLoss.law (∑ i, a i) s) (law a s) := by
  refine ⟨measurable_total.aemeasurable, ?_⟩
  ext D hD
  rw [Measure.map_apply measurable_total hD,law,cond_apply (measurable_total measurableSet_Iic),
    ErlangLoss.law,cond_apply measurableSet_Iic,cutoff, ←preimage_inter,
    ←Measure.map_apply measurable_total (measurableSet_Iic.inter hD), (sum_offered a).map_eq]

omit [DecidableEq I] in
theorem full (a : I → ℝ≥0) (s : ℕ) : (law a s).real {n | total n = s} = ErlangLoss.blocking (∑ i, a i) s := by
  have hh := (total_law a s).measureReal_eq (p := fun n => n = s) (measurableSet_singleton s)
  exact hh.trans (ErlangLoss.full_probability _ _)

omit [DecidableEq I] in
theorem mass (a : I → ℝ≥0) (s : ℕ) (n : I → ℕ) (hn : total n ≤ s) :
    (law a s).real {n} = productWeight (fun i => ErlangLoss.weight (a i)) n /
      ErlangLoss.normalizer (∑ i, a i) s := by
  rw [law,measureReal_def,cond_apply (measurable_total measurableSet_Iic),cutoff,
    inter_eq_right.mpr (show ({n} : Set (I → ℕ)) ⊆ total ⁻¹' Iic s from singleton_subset_iff.mpr hn),ENNReal.toReal_mul,ENNReal.toReal_inv]
  change ((poissonMeasure (∑ i, a i)).real (Iic s))⁻¹ * (offered a).real {n} = _
  rw [ErlangLoss.poisson_truncation,offered,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
  change _ * (∏ i, (poissonMeasure (a i)).real {n i}) = _
  simp_rw [poissonMeasure_real_singleton]
  have prod (i : I) : Real.exp (-(a i : ℝ)) * (a i : ℝ)^n i / (n i).factorial =
      Real.exp (-(a i : ℝ)) * ErlangLoss.weight (a i) (n i) := by simp [ErlangLoss.weight,mul_div_assoc]
  simp_rw [prod,Finset.prod_mul_distrib,←Real.exp_sum,Finset.sum_neg_distrib,NNReal.coe_sum]
  unfold productWeight
  field_simp [(Real.exp_pos _).ne', (ErlangLoss.normalizer_pos (∑ i, a i) s).ne']

theorem class_balance (a : I → ℝ≥0) (speed : I → ℝ) (s : ℕ) (n : I → ℕ) (j : I)
    (hn : total n < s) :
    (law a s).real {addCustomer n j} * ((n j+1 : ℕ) : ℝ) * speed j =
      (law a s).real {n} * a j * speed j := by
  have htot : total (addCustomer n j) = total n + 1 := by
    unfold total addCustomer
    rw [Finset.sum_update_of_mem (Finset.mem_univ j),Finset.sdiff_singleton_eq_erase,
      ←Finset.add_sum_erase Finset.univ n (Finset.mem_univ j)]
    omega
  rw [mass _ _ _ (htot ▸ hn),mass _ _ _ hn.le]
  have hh := product_step (fun i => ErlangLoss.weight (a i)) (fun _ k => (k : ℝ)) a
    (fun i k => by exact_mod_cast ErlangLoss.weight_step (a i) k) n j
  simp only [div_mul_eq_mul_div,hh]

end LeanQueueingTheory.Queue.MulticlassLoss

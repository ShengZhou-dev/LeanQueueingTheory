import LeanQueueingTheory.Probability.CategoricalBlocks

/-! # Independent Poisson counts obtained from one Poisson clock with iid labels -/
namespace LeanQueueingTheory.Probability.Categorical
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
variable {L : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace L] [MeasurableSingletonClass L]
variable (p : PMF L)

noncomputable def parameter (r : ℝ≥0) (i : L) := r*(p i).toNNReal

omit [DecidableEq L] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem parameter_sum (r : ℝ≥0) : ∑ i, parameter p r i = r := by
  have ht := p.tsum_coe
  rw [tsum_fintype] at ht
  have w : ∑ i, (p i).toNNReal = 1 := by
    apply ENNReal.coe_injective
    simpa [ENNReal.ofNNReal_finsetSum,ENNReal.coe_toNNReal (p.apply_ne_top _)] using ht
  simp [parameter,←Finset.mul_sum,w]

noncomputable def productLaw (r : ℝ≥0) := Measure.pi (fun i => poissonMeasure (parameter p r i))
instance (r : ℝ≥0) : IsProbabilityMeasure (productLaw p r) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

omit [DecidableEq L] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem atoms (r : ℝ≥0) (v : L → ℕ) :
    (productLaw p r).real {v} = ∏ i, (poissonMeasure (parameter p r i)).real {v i} := by
  simp only [productLaw,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]

theorem poisson_step (r : ℝ≥0) (n : ℕ) :
    (n+1:ℝ)*(poissonMeasure r).real {n+1} = r*(poissonMeasure r).real {n} := by
  simp only [poissonMeasure_real_singleton]
  exact Poisson.mass_succ r n

omit [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem product_step (r : ℝ≥0) (v : L → ℕ) (i : L) (h : 0<v i) :
    (v i:ℝ)*(productLaw p r).real {v} = parameter p r i*(productLaw p r).real {previous v i} := by
  rw [atoms,atoms,←Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ←Finset.prod_erase_mul _ (fun j => (poissonMeasure (parameter p r j)).real {previous v i j}) (Finset.mem_univ i)]
  have e : (∏ j ∈ Finset.univ.erase i, (poissonMeasure (parameter p r j)).real {previous v i j}) =
      ∏ j ∈ Finset.univ.erase i, (poissonMeasure (parameter p r j)).real {v j} := by
    apply Finset.prod_congr rfl; intro j hj
    rw [previous,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e,previous,Function.update_self,mul_left_comm,mul_left_comm (parameter p r i:ℝ)]
  congr 1
  have step := poisson_step (parameter p r i) (v i-1)
  rw [←Nat.cast_add_one,Nat.sub_add_cancel h] at step
  exact step

/-- The joint atom follows from the Poisson size-bias identity and the
first-mark recursion, with no division by a label rate. -/
theorem poissonized_atom (r : ℝ≥0) (n : ℕ) (v : L → ℕ) (hv : ∑ i, v i=n) :
    (poissonMeasure r).real {n}*(counts p n).real {v} = (productLaw p r).real {v} := by
  induction n generalizing v with
  | zero =>
    have z : v=0 := by
      funext i
      exact Nat.eq_zero_of_le_zero (hv ▸ (Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ i)))
    subst v
    rw [zero_counts,atoms]
    simp only [measureReal_def,Measure.dirac_apply_of_mem (mem_singleton _),ENNReal.toReal_one,mul_one]
    change (poissonMeasure r).real {0} = ∏ i, (poissonMeasure (parameter p r i)).real {0}
    simp [poissonMeasure_real_singleton,←Real.exp_sum,Finset.sum_neg_distrib,←NNReal.coe_sum,parameter_sum]
  | succ n ih =>
    have hs : (n+1:ℝ)≠0 := by positivity
    apply mul_left_cancel₀ hs
    rw [←mul_assoc,poisson_step,counts_succ,Finset.mul_sum]
    have term (i : L) : (r:ℝ)*(poissonMeasure r).real {n}*
        (if 0<v i then (p i).toReal*(counts p n).real {previous v i} else 0) =
          (v i:ℝ)*(productLaw p r).real {v} := by
      by_cases h : 0<v i
      · have ht := previous_total v i h
        rw [hv] at ht
        rw [if_pos h,product_step p r v i h,←ih _ (Nat.add_right_cancel ht),parameter,NNReal.coe_mul,
          ENNReal.coe_toNNReal_eq_toReal]
        ring
      · simp [Nat.eq_zero_of_not_pos h]
    simp_rw [term]
    rw [←Finset.sum_mul,←Nat.cast_sum,hv,Nat.cast_add_one]

/-- Conditioning on any Poisson total and integrating out the marks
gives the product law, including zero total intensity. -/
theorem poisson_mixture (r : ℝ≥0) (v : L → ℕ) :
    (∫⁻ n, counts p n {v} ∂poissonMeasure r) = productLaw p r {v} := by
  rw [lintegral_countable',tsum_eq_single (∑ i, v i)]
  · apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (measure_ne_top _ _)).mp
    rw [ENNReal.toReal_mul,mul_comm]
    exact poissonized_atom p r _ v rfl
  · intro n hn; rw [counts_support p n v (Ne.symm hn),zero_mul]

end LeanQueueingTheory.Probability.Categorical

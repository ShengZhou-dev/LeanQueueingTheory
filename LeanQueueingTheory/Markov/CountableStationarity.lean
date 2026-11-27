import LeanQueueingTheory.Markov.CountableEquations

/-! # Generator identification and stationary column balance -/
namespace LeanQueueingTheory.Markov.CountableGenerator
open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
set_option backward.isDefEq.respectTransparency false
variable (C : CountableGenerator)

theorem prob_zero (i j : ℕ) : C.prob 0 i j=if i=j then 1 else 0 := by
  by_cases eq : i=j <;> simp [prob,C.identity,eq]

theorem infinitesimal (i j : ℕ) :
    HasDerivWithinAt (fun t => C.prob t i j) (C.Q i j) (Ici 0) 0 := by
  simpa only [C.prob_zero,mul_ite,mul_one,mul_zero,tsum_ite_eq] using C.backward le_rfl i j

theorem column_lipschitz (j : ℕ) (col : Summable (fun k => |C.Q k j|)) (i : ℕ) :
    LipschitzOnWith (Real.toNNReal (∑' k,|C.Q k j|)) (fun t => C.prob t i j) (Ici 0) := by
  apply (convex_Ici (0:ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (fun t ht => C.forward ht i j col)
  intro t ht
  have bound (k : ℕ) : ‖C.prob t i k*C.Q k j‖ ≤ |C.Q k j| := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (C.prob_bounds ht i k).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (C.prob_bounds ht i k).2
  rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ (tsum_nonneg fun _ => abs_nonneg _)]
  exact (norm_tsum_le_tsum_norm (col.of_nonneg_of_le (fun _ => norm_nonneg _) bound)).trans
    ((col.of_nonneg_of_le (fun _ => norm_nonneg _) bound).tsum_le_tsum bound col)

theorem invariant_column (π : Measure ℕ) [IsProbabilityMeasure π]
    (inv : ∀ t : ℝ≥0,(C.transition t).Invariant π) (j : ℕ) (col : Summable (fun k => |C.Q k j|)) :
    ∫ i,C.Q i j ∂π = 0 := by
  let B := ∑' k,|C.Q k j|
  have nn : 0≤B := tsum_nonneg fun _ => abs_nonneg _
  let X := fun (t : ℝ) (i : ℕ) => (C.prob t i j-C.prob 0 i j)/t
  have eq {t : ℝ} (ht : 0≤t) : ∫ i,C.prob t i j ∂π=π.real {j} := by
    have h := congrArg (fun μ : Measure ℕ => μ {j}) (inv ⟨t,ht⟩)
    rw [Measure.bind_apply (measurableSet_singleton _) (C.transition _).aemeasurable] at h
    simp_rw [C.atom] at h
    exact (integral_toReal Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun i => lt_of_le_of_lt ((ENNReal.le_tsum j).trans (C.row_le ht i)) ENNReal.one_lt_top)).trans
      (congrArg ENNReal.toReal h)
  have integ {t : ℝ} (ht : 0≤t) : Integrable (fun i => C.prob t i j) π :=
    (integrable_const (1:ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun i => by
      rw [Real.norm_eq_abs,abs_of_nonneg (C.prob_bounds ht i j).1]; exact (C.prob_bounds ht i j).2)
  have slopes {t : ℝ} (ht : 0<t) (i : ℕ) : ‖X t i‖ ≤ B := by
    have h := (C.column_lipschitz j col i).dist_le_mul t (show t ∈ Ici 0 from ht.le) 0 (show (0:ℝ) ∈ Ici 0 from self_mem_Ici)
    change |C.prob t i j-C.prob 0 i j| ≤ (B.toNNReal:ℝ)*|t-0| at h
    rw [Real.coe_toNNReal B nn,sub_zero,abs_of_pos ht] at h
    simpa [X,Real.norm_eq_abs,abs_div,abs_of_pos ht] using (div_le_iff₀ ht).mpr h
  have h := tendsto_integral_filter_of_dominated_convergence (μ := π) (l := 𝓝[>] (0:ℝ)) (F := X) (f := fun i => C.Q i j) (fun _ => B)
    (.of_forall fun _ => Measurable.of_discrete.aestronglyMeasurable)
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact ae_of_all _ (slopes ht)) (integrable_const _)
    (ae_of_all _ fun i => by
      have p := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp ((C.infinitesimal i j).mono Ioi_subset_Ici_self)
      exact p.congr (fun x => by simp [X,slope_def_field]))
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0≤t := le_of_lt ht
  simp [X,integral_div,integral_sub (integ ht') (integ le_rfl),eq ht',eq le_rfl]

end LeanQueueingTheory.Markov.CountableGenerator

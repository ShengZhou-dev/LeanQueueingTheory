import LeanQueueingTheory.Markov.ExhaustionContinuity

/-! # Differential Kolmogorov equations for minimal countable transitions -/
namespace LeanQueueingTheory.Markov.CountableGenerator
open Matrix NormedSpace MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable (C : CountableGenerator)

private theorem derivative_series (i j : ℕ) (a : ℕ → ℝ) (l r : ℕ → ℕ)
    (summ : Summable (fun k => |a k|))
    (der : ∀ n, i<n → j<n → ∀ t : ℝ, HasDerivAt (fun s => C.realBox n s i j)
      (∑ k : Fin n,a k*C.realBox n t (l k) (r k)) t)
    {t : ℝ} (ht : 0≤t) :
    HasDerivWithinAt (fun s => C.prob s i j) (∑' k,a k*C.prob t (l k) (r k)) (Ici 0) t := by
  let F := fun (n : ℕ) (x : ℝ) => ∑ k : Fin n,a k*C.realBox n x (l k) (r k)
  let f := fun x : ℝ => ∑' k,a k*C.prob (max 0 x) (l k) (r k)
  have bound (a z : ℝ) (hz : z ∈ Icc 0 1) : ‖a*z‖≤|a| := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hz.1]; exact mul_le_of_le_one_right (abs_nonneg a) hz.2
  have cont (n : ℕ) : Continuous (F n) := continuous_finsetSum _ fun k _ =>
    continuous_const.mul (C.realBox_continuous n (l k) (r k))
  have fcont : Continuous f := continuous_tsum (fun k => continuous_const.mul
    ((C.prob_continuous (l k) (r k)).comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)))
    summ (fun k x => bound _ _ (C.prob_bounds (le_max_left 0 x) _ _))
  have B (n : ℕ) {u : ℝ} (hu : 0≤u) : ‖F n u‖ ≤ ∑' k, |a k| := by
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ k : Fin n,|a k| := Finset.sum_le_sum fun k _ => bound _ _ (C.box_bounds n hu _ _)
      _ ≤ _ := by rw [Fin.sum_univ_eq_sum_range (fun k => |a k|)]; exact summ.sum_le_tsum _ (fun _ _ => abs_nonneg _)
  have point {u : ℝ} (hu : 0≤u) : Tendsto (fun n => F n u) atTop (𝓝 (f u)) := by
    let g := fun n k : ℕ => if k<n then a k*C.realBox n u (l k) (r k) else 0
    have sums (n : ℕ) : (∑' k,g n k)=F n u := by
      rw [tsum_eq_sum (s := Finset.range n) (fun k hk => if_neg fun e => hk (Finset.mem_range.mpr e)),←Fin.sum_univ_eq_sum_range]
      simp [F]
    have e := tendsto_tsum_of_dominated_convergence (f := g) summ (g := fun k => a k*C.prob u (l k) (r k))
      (fun k => ((C.prob_limit hu (l k) (r k)).const_mul (a k)).congr'
        ((eventually_gt_atTop k).mono fun n hn => (if_pos hn).symm))
      (.of_forall fun n k => by by_cases hk : k<n
                                · rw [show g n k=_ from if_pos hk]; exact bound _ _ (C.box_bounds n hu _ _)
                                · simp [g,hk])
    simpa only [sums,f,max_eq_right hu] using e
  have primitive {b : ℝ} (hb : 0≤b) : C.prob b i j=C.prob 0 i j + ∫ u in (0:ℝ)..b, f u := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 b)) (fun _ => ∑' k, |a k|)
      (fun n => (cont n).aestronglyMeasurable) (integrable_const _)
      (fun n => (ae_restrict_mem measurableSet_Ioc).mono fun u hu => B n hu.1.le)
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => point hu.1.le)
    simp_rw [←intervalIntegral.integral_of_le hb] at h
    rw [add_comm]; apply eq_add_of_sub_eq
    apply tendsto_nhds_unique ((C.prob_limit hb i j).sub (C.prob_limit le_rfl i j))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (max i j)] with n hn
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => der n ((le_max_left ..).trans_lt hn) ((le_max_right ..).trans_lt hn) u) ((cont n).intervalIntegrable ..)
  have h := (intervalIntegral.integral_hasDerivAt_right (fcont.intervalIntegrable 0 t)
    fcont.aestronglyMeasurable.stronglyMeasurableAtFilter fcont.continuousAt).const_add (C.prob 0 i j)
  have he : f t = ∑' k,a k*C.prob t (l k) (r k) := by dsimp only [f]; rw [max_eq_right ht]
  rw [←he]
  exact h.hasDerivWithinAt.congr_of_mem (s := Ici 0) (fun _ hu => primitive hu) ht

theorem backward {t : ℝ} (ht : 0≤t) (i j : ℕ) :
    HasDerivWithinAt (fun s => C.prob s i j) (∑' k,C.Q i k*C.prob t k j) (Ici 0) t := by
  apply C.derivative_series i j (C.Q i) id (fun _ => j) (C.row_abs i) _ ht
  intro n hi hj u
  simpa [realBox,hi,hj,Matrix.mul_apply,box] using (C.finite_derivatives n ⟨i,hi⟩ ⟨j,hj⟩ u).1

theorem forward {t : ℝ} (ht : 0≤t) (i j : ℕ) (col : Summable (fun k => |C.Q k j|)) :
    HasDerivWithinAt (fun s => C.prob s i j) (∑' k,C.prob t i k*C.Q k j) (Ici 0) t := by
  simp_rw [mul_comm (C.prob t i _)]
  apply C.derivative_series i j (fun k => C.Q k j) (fun _ => i) id col _ ht
  intro n hi hj u
  simpa [realBox,hi,hj,Matrix.mul_apply,box,mul_comm] using (C.finite_derivatives n ⟨i,hi⟩ ⟨j,hj⟩ u).2

end LeanQueueingTheory.Markov.CountableGenerator

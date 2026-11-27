import LeanQueueingTheory.Markov.CountableStationarity

/-! # Integrated forward equation with arbitrarily large incoming rates

The incoming flux is summed as a nonnegative integral. No summability of
an entire generator column or uniform bound on exit rates is required.
-/
namespace LeanQueueingTheory.Markov.CountableGenerator
open Matrix MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable (C : CountableGenerator)

noncomputable def incoming (k j : ℕ) : ℝ≥0∞ := if k=j then 0 else ENNReal.ofReal (C.Q k j)

private noncomputable def flux (n : ℕ) (t : ℝ) (i j : ℕ) :=
  ∑' k,C.killedEntry n t i k*C.incoming k j

private theorem flux_eq (n : ℕ) (a b : Fin n) (u : ℝ) :
    C.flux n u a b = ∑ k : Fin n, ENNReal.ofReal (C.finite n u a k)*C.incoming k b := by
  unfold flux
  rw [←tsum_fin]
  apply tsum_congr; intro k
  by_cases hk : k<n <;> simp [killedEntry,hk]

private theorem finite_flux (n : ℕ) (a b : Fin n) {t : ℝ} (ht : 0≤t) :
    (∫⁻ u in Ioc 0 t,C.flux n u a b) = ENNReal.ofReal
      (C.finite n t a b-C.finite n 0 a b-C.Q b b*(∫ u in (0:ℝ)..t,C.finite n u a b)) := by
  let f := fun u : ℝ => ∑ k : Fin n, if k=b then 0 else C.finite n u a k*C.Q k b
  have cont (k : Fin n) : Continuous (fun u => C.finite n u a k) := by
    simpa [realBox] using C.realBox_continuous n a k
  have fc : Continuous f := continuous_finsetSum _ fun k _ => by
    by_cases e : k=b
    · simpa only [if_pos e] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
    · simpa only [if_neg e] using (cont k).mul_const (C.Q k b)
  have split (u : ℝ) : (C.finite n u*C.box n) a b=f u+C.Q b b*C.finite n u a b := by
    rw [Matrix.mul_apply,←Finset.sum_erase_add _ _ (Finset.mem_univ b)]
    congr 1
    · unfold f; rw [←Finset.sum_erase_add _ _ (Finset.mem_univ b),if_pos rfl,add_zero]
      exact Finset.sum_congr rfl fun k hk => (if_neg (Finset.mem_erase.mp hk).1).symm
    · exact mul_comm ..
  have nn {u : ℝ} (hu : 0≤u) : 0≤f u := Finset.sum_nonneg fun k _ => by
    split
    · rfl
    · rename_i h; exact mul_nonneg ((C.finite_sub n hu a).1 _) (C.off _ _ (fun e => h (Fin.ext e)))
  have eu {u : ℝ} (hu : 0≤u) : C.flux n u a b = ENNReal.ofReal (f u) := by
    rw [C.flux_eq]
    have h (k : Fin n) : ENNReal.ofReal (C.finite n u a k)*C.incoming k b =
        ENNReal.ofReal (if k=b then 0 else C.finite n u a k*C.Q k b) := by
      by_cases e : k=b
      · subst k; simp [incoming]
      · simp [incoming,show k.val≠b.val from fun q => e (Fin.ext q),e,ENNReal.ofReal_mul ((C.finite_sub n hu a).1 k)]
    simp_rw [h]
    rw [←ENNReal.ofReal_sum_of_nonneg]; intro k _
    split; · rfl
    rename_i ne; exact mul_nonneg ((C.finite_sub n hu a).1 _) (C.off _ _ fun e => ne (Fin.ext e))
  rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu => eu hu.1.le),
    ←ofReal_integral_eq_lintegral_ofReal ((fc.intervalIntegrable 0 t).1) ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu => nn hu.1.le),
    ←intervalIntegral.integral_of_le ht]
  congr 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t)
    (fun u _ => (C.finite_derivatives n a b u).2) (by
      simp_rw [split]; exact (fc.add (continuous_const.mul (cont b))).intervalIntegrable ..)
  simp_rw [split] at h
  have ic : IntervalIntegrable (fun u => C.Q b b*C.finite n u a b) volume 0 t := (continuous_const.mul (cont b)).intervalIntegrable ..
  rw [intervalIntegral.integral_add (fc.intervalIntegrable ..) ic,
    intervalIntegral.integral_const_mul] at h
  linarith

theorem forward_integral {t : ℝ} (ht : 0≤t) (i j : ℕ) :
    (∫⁻ u in Ioc 0 t, ∑' k,C.entry u i k*C.incoming k j) = ENNReal.ofReal
      (C.prob t i j-C.prob 0 i j-C.Q j j*(∫ u in (0:ℝ)..t,C.prob u i j)) := by
  have fm (n : ℕ) : Measurable (fun u => C.flux n u i j) := by
    refine Measurable.tsum fun k => Measurable.mul_const ?_ _
    by_cases hi : i<n <;> by_cases hk : k<n
    · simpa [killedEntry,realBox,hi,hk] using (C.realBox_continuous n i k).measurable.ennreal_ofReal
    all_goals simp [killedEntry,hi,hk]
  have mono (u : ℝ) (hu : 0≤u) : Monotone (fun n => C.flux n u i j) := fun _ _ hn =>
    ENNReal.tsum_le_tsum fun k => mul_le_mul_left (C.increasing hu i k hn) _
  have lim {u : ℝ} (hu : 0≤u) : (∑' k,C.entry u i k*C.incoming k j) = ⨆ n,C.flux n u i j := by
    simp_rw [entry,ENNReal.iSup_mul,←lintegral_count]
    rw [lintegral_iSup (f := fun n k => C.killedEntry n u i k*C.incoming k j) (fun _ => Measurable.of_discrete) (fun a b h k => mul_le_mul_left (C.increasing hu i k h) _)]
    simp only [flux,lintegral_count]
  rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu => lim hu.1.le),
    lintegral_iSup_ae fm (fun n => (ae_restrict_mem measurableSet_Ioc).mono fun _ hu => mono _ hu.1.le (Nat.le_succ n))]
  have hl := tendsto_atTop_iSup (fun n m (h : n≤m) => lintegral_mono_ae
    ((ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) t) measurableSet_Ioc).mono fun u hu => mono u hu.1.le h))
  have hi := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 t)) (fun _ => (1:ℝ))
    (fun n => (C.realBox_continuous n i j).aestronglyMeasurable) (integrable_const _)
    (fun n => (ae_restrict_mem measurableSet_Ioc).mono fun _ hu => by
      rw [Real.norm_eq_abs,abs_of_nonneg (C.box_bounds n hu.1.le i j).1]; exact (C.box_bounds n hu.1.le i j).2)
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => C.prob_limit hu.1.le i j)
  simp_rw [←intervalIntegral.integral_of_le ht] at hi
  apply tendsto_nhds_unique hl
  apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (((C.prob_limit ht i j).sub (C.prob_limit le_rfl i j)).sub (hi.const_mul (C.Q j j)))).congr'
  filter_upwards [eventually_gt_atTop (max i j)] with n hn
  have hi' := (le_max_left i j).trans_lt hn
  have hj' := (le_max_right i j).trans_lt hn
  simpa [realBox,hi',hj'] using (C.finite_flux n ⟨i,hi'⟩ ⟨j,hj'⟩ ht).symm

end LeanQueueingTheory.Markov.CountableGenerator

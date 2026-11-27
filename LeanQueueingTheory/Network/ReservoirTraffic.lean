import LeanQueueingTheory.Network.ServiceProduct

/-! # Turning external input and exits into class routing through reservoirs -/
namespace LeanQueueingTheory.Network.Routing
open scoped ENNReal NNReal
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G] (R : Routing I)
  (e v : I → ℝ≥0) (group : I → G)

noncomputable def inputRate (g : G) := ∑ i, if group i = g then e i else 0

noncomputable def withSources : G ⊕ I → ℝ≥0 := Sum.elim (inputRate e group) v

noncomputable def reservoirFlow : G ⊕ I → G ⊕ I → ℝ≥0
  | .inl _, .inl _ => 0
  | .inl g, .inr i => if group i = g then e i else 0
  | .inr i, .inl g => if group i = g then v i * R.exitProb i else 0
  | .inr i, .inr j => v i * R.route i j

theorem reservoir_row (z : G ⊕ I) : ∑ t, R.reservoirFlow e v group z t = withSources e v group z := by
  cases z with
  | inl g => simp [Fintype.sum_sum_type,reservoirFlow,inputRate,withSources]
  | inr i =>
    have h : (∑ j, R.route i j) + R.exitProb i = 1 := by exact_mod_cast R.row_sum i
    simp [Fintype.sum_sum_type,reservoirFlow,withSources,← Finset.mul_sum,← mul_add,add_comm (R.exitProb i),h]

omit [Fintype G] in
private theorem groupExit (tr : R.Traffic e v) (same : ∀ i j, group i ≠ group j → R.route i j = 0) (g : G) :
    (∑ i, if group i = g then v i * R.exitProb i else 0) = inputRate e group g := by
  let vg := fun i => if group i = g then v i else 0
  let eg := fun i => if group i = g then e i else 0
  have sub : R.Traffic eg vg := by
    intro j
    by_cases hj : group j = g
    · simp only [vg,eg,if_pos hj]
      rw [tr j]; congr 1; apply Finset.sum_congr rfl; intro i _
      by_cases hi : group i = g
      · simp [hi]
      · simp [hi,same i j (fun h => hi (h.trans hj))]
    · simp only [vg,eg,if_neg hj,NNReal.coe_zero,zero_add]
      symm; apply Finset.sum_eq_zero; intro i _
      by_cases hi : group i = g
      · simp [hi,same i j (fun h => hj (h.symm.trans hi))]
      · simp [hi]
  have h : ∑ i, vg i * R.exitProb i = ∑ i, eg i := by exact_mod_cast R.exit_flow sub
  simpa [vg,eg,inputRate,ite_zero_mul] using h

theorem reservoir_column (tr : R.Traffic e v) (same : ∀ i j, group i ≠ group j → R.route i j = 0)
    (t : G ⊕ I) : ∑ z, R.reservoirFlow e v group z t = withSources e v group t := by
  cases t with
  | inl g =>
    simpa only [Fintype.sum_sum_type,reservoirFlow,Finset.sum_const_zero,zero_add,withSources,Sum.elim_inl] using R.groupExit e v group tr same g
  | inr j =>
    simp only [Fintype.sum_sum_type,reservoirFlow,Finset.sum_ite_eq,Finset.mem_univ,if_true,withSources,Sum.elim_inr]
    exact_mod_cast (tr j).symm

private theorem rowMass (z : G ⊕ I) :
    (∑' t, (R.reservoirFlow e v group z t : ℝ≥0∞)) = withSources e v group z := by
  rw [tsum_fintype,← ENNReal.ofNNReal_finsetSum,R.reservoir_row]

noncomputable def reservoirRouting (z : G ⊕ I) : PMF (G ⊕ I) :=
  if h : withSources e v group z = 0 then PMF.pure z else
    PMF.normalize (fun t => (R.reservoirFlow e v group z t : ℝ≥0∞))
      (by rw [R.rowMass]; exact ENNReal.coe_ne_zero.mpr h) (by rw [R.rowMass]; exact ENNReal.coe_ne_top)

theorem routed_mass (z t : G ⊕ I) : (withSources e v group z : ℝ≥0∞) * R.reservoirRouting e v group z t =
    R.reservoirFlow e v group z t := by
  unfold reservoirRouting
  split <;> rename_i h
  · have hz : R.reservoirFlow e v group z t = 0 :=
      nonpos_iff_eq_zero.mp ((Finset.single_le_sum (f := R.reservoirFlow e v group z) (fun _ _ => zero_le) (Finset.mem_univ t)).trans_eq
        ((R.reservoir_row e v group z).trans h))
    simp [h,hz]
  · rw [PMF.normalize_apply,R.rowMass,mul_left_comm,ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr h) ENNReal.coe_ne_top,mul_one]

theorem augmented_traffic (tr : R.Traffic e v) (same : ∀ i j, group i ≠ group j → R.route i j = 0) (t : G ⊕ I) :
    (∑' z, (withSources e v group z : ℝ≥0∞) * R.reservoirRouting e v group z t) = withSources e v group t := by
  simp only [R.routed_mass,tsum_fintype,← ENNReal.ofNNReal_finsetSum,R.reservoir_column e v group tr same]

theorem augmented_chain (same : ∀ i j, group i ≠ group j → R.route i j = 0) (z t : G ⊕ I)
    (p : R.reservoirRouting e v group z t ≠ 0) : Sum.elim id group z = Sum.elim id group t := by
  classical
  by_cases hz : withSources e v group z = 0
  · have eq : z = t := by by_contra ne; exact p (by simp [reservoirRouting,hz,PMF.pure_apply,Ne.symm ne])
    rw [eq]
  · have flux : R.reservoirFlow e v group z t ≠ 0 := by
      intro h; have m := R.routed_mass e v group z t
      rw [h,ENNReal.coe_zero] at m
      exact (mul_ne_zero (ENNReal.coe_ne_zero.mpr hz) p) m
    cases z <;> cases t <;> simp only [reservoirFlow,ne_eq,Sum.elim_inl,Sum.elim_inr,id_eq] at *
    · contradiction
    · by_contra ne; exact flux (if_neg (Ne.symm ne))
    · by_contra ne; exact flux (if_neg ne)
    · by_contra ne; exact flux (by rw [same _ _ ne,mul_zero])

end LeanQueueingTheory.Network.Routing

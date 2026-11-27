import LeanQueueingTheory.Network.ServiceFlux

/-! # Instantaneous jobs in a service race

A zero length collapses the service box. Only its corresponding face can
still have positive flux. The clock rings immediately and reflection of
the surviving coordinates preserves their conditional law.
-/
namespace LeanQueueingTheory.Network.ServiceBox
open MeasureTheory Set
open scoped ENNReal
variable {n : ℕ} (v L : Ages n)

private def mirror (j : Fin (n+1)) (y : Face n) : Face n := fun i => L (j.succAbove i)-y i

private theorem mirror_face (j : Fin (n+1)) : MeasurePreserving (mirror L j)
    (volume.restrict (faceBox L j)) (volume.restrict (faceBox L j)) := by
  have m : MeasurePreserving (mirror L j) volume volume := volume_preserving_pi fun i =>
    (volume : Measure ℝ).measurePreserving_sub_left _
  have cut : mirror L j ⁻¹' faceBox L j = faceBox L j := by
    ext y
    change (∀ i, 0 < L _ - y i ∧ L _ - y i < L _) ↔ ∀ i, 0 < y i ∧ y i < L _
    apply forall_congr' fun i => by constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  simpa only [cut] using m.restrict_preimage (measurable_faceBox L j)

private theorem reflect_zero {j : Fin (n+1)} (hz : L j = 0) (y : Face n) :
    reflect L (start j y) = start j (mirror L j y) := by
  ext i
  induction i using j.succAboveCases <;> simp [reflect,start,hz,mirror]

theorem exit_flux_nonneg (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, 0 ≤ L i) (ha : (running v).Nonempty) :
    (flux v L).map (fun z => entrance v (reflect L z)) = flux v L := by
  by_cases positive : ∀ i, 0 < L i
  · exact exit_flux v L hv positive ha
  push Not at positive
  obtain ⟨j,hj⟩ := positive
  have hz := le_antisymm hj (hp j)
  apply Measure.ext_of_lintegral
  intro f hf
  have m : Measurable (fun z => entrance v (reflect L z)) := (measurable_entrance v).comp (show Measurable (reflect L) from measurable_const.sub measurable_id)
  rw [lintegral_map hf m,flux_integral v L (f := fun z => f (entrance v (reflect L z))) (hf.comp m),flux_integral v L hf]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = j
  · subst k
    by_cases active : 0 < v j
    · congr 1
      have pres := mirror_face L j
      conv_rhs => rw [← pres.map_eq,lintegral_map (f := fun y => f (start j y)) (hf.comp (measurable_start j)) pres.measurable]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurable_faceBox L j)] with y hy
      rw [reflect_zero L hz]
      have inside : mirror L j y ∈ faceBox L j :=
        fun i => ⟨sub_pos.mpr (hy i).2,sub_lt_self _ (hy i).1⟩
      have hc := clock_start v L j inside active
      simp only [entrance,hc,neg_zero]
      congr 1
      ext i
      simp [travel]
    · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt active)]
  · obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (Ne.symm hk)
    have empty : faceBox L k = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
      (lt_irrefl (0:ℝ)) (by have h := (hy i).1.trans (hy i).2; rw [hi,hz] at h; exact h)
    simp [empty]

end LeanQueueingTheory.Network.ServiceBox

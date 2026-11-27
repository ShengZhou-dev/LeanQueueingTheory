import LeanQueueingTheory.Probability.CramerTruncation
import Mathlib.Probability.Independence.Integration

/-! # Finite-product change of measure for a truncated exponential tilt -/
namespace LeanQueueingTheory.Probability.LargeDeviations.Cramer
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology ENNReal
noncomputable section
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ]

private theorem product_density [IsProbabilityMeasure ν] (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hwν : ∀ A, MeasurableSet A → ν A = ∫⁻ z in A, w z ∂μ) (n : ℕ) :
    sample ν n = (sample μ n).withDensity (fun u => ∏ i, w (u i)) := by
  apply Measure.pi_eq
  intro A hA
  let W := fun i : Fin n => (A i).indicator w
  have mW (i) : Measurable (W i) := hw.indicator (hA i)
  have rectangle (u : Fin n → ℝ) :
      (univ.pi A).indicator (fun v => ∏ i, w (v i)) u = ∏ i, W i (u i) := by
    by_cases h : ∀ i, u i ∈ A i
    · rw [indicator_of_mem (mem_univ_pi.mpr h)]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i) _).symm
    · push Not at h
      obtain ⟨j,hj⟩ := h
      rw [indicator_of_notMem (fun hu => hj (mem_univ_pi.mp hu j))]
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA),←lintegral_indicator (MeasurableSet.univ_pi hA)]
  simp_rw [rectangle]
  have indep := iIndepFun_pi (μ := fun _ : Fin n => μ) (fun i => (mW i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ indep (fun i => (mW i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  have law := measurePreserving_eval (fun _ : Fin n => μ) i
  exact (law.lintegral_comp (mW i)).trans ((lintegral_indicator (hA i) w).trans (hwν _ (hA i)).symm)

abbrev tiltedCut (μ : Measure ℝ) (k : ℕ) (t : ℝ) := (cut μ k).tilted (fun z => t*z)

/-- On any measurable set of sample means on which the log likelihood
exceeds b, transfer a lower bound from the tilted sampling law. -/
theorem change_bound (k : ℕ) (t : ℝ) (nz : cut μ k ≠ 0) (n : ℕ) {b : ℝ} {B : Set ℝ}
    (hB : MeasurableSet B) (cost : ∀ z ∈ B, b ≤ cgf id (cut μ k) t - t*z) :
    prob (tiltedCut μ k t) n B ≤ ENNReal.ofReal (exp (-(n:ℝ)*b))*prob μ n B := by
  let : NeZero (cut μ k) := ⟨nz⟩
  let : IsProbabilityMeasure (tiltedCut μ k t) := isProbabilityMeasure_tilted (cut_integrable μ k t)
  let L := cgf id (cut μ k) t
  let v := fun z : ℝ => ENNReal.ofReal (exp (t*z-L))
  let w := (box k).indicator v
  have hw : Measurable w := (by fun_prop : Measurable v).indicator measurableSet_Icc
  have law (A : Set ℝ) (hA : MeasurableSet A) : tiltedCut μ k t A = ∫⁻ z in A, w z ∂μ := by
    change ((cut μ k).tilted (fun z => t*id z)) A = _
    rw [tilted_mul_apply_cgf' (X := id) hA (cut_integrable μ k t)]
    change (∫⁻ z in A, v z ∂μ.restrict (box k)) = ∫⁻ z in A, (box k).indicator v z ∂μ
    rw [lintegral_indicator (show MeasurableSet (box k) from measurableSet_Icc),Measure.restrict_restrict (show MeasurableSet (box k) from measurableSet_Icc),
      Measure.restrict_restrict hA,inter_comm]
  rw [prob,product_density w hw law,withDensity_apply _ ((measurable_average n) hB)]
  have bound (u : Fin n → ℝ) (hu : average n u ∈ B) :
      (∏ i, w (u i)) ≤ ENNReal.ofReal (exp (-(n:ℝ)*b)) := by
    apply (Finset.prod_le_prod' (fun i _ => show w (u i) ≤ v (u i) from indicator_le_self' (fun _ _ => bot_le) _)).trans
    change (∏ i, ENNReal.ofReal (exp (t*u i-L))) ≤ _
    rw [←ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le),←Real.exp_sum,
      Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    by_cases z : n = 0
    · subst n; simp
    have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
    have h := mul_le_mul_of_nonneg_right (cost _ hu) hn.le
    dsimp [average] at h
    field_simp at h
    dsimp [L]; linarith
  apply (lintegral_mono_ae ((ae_restrict_mem ((measurable_average n) hB)).mono bound)).trans
  simp [prob,lintegral_const]

end
end LeanQueueingTheory.Probability.LargeDeviations.Cramer

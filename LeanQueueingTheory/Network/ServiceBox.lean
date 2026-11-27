import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

/-! # Age coordinates during an uninterrupted service flight

Conditionally on the full workloads, the ages lie in a rectangular box. At
fixed population each age advances at a fixed speed, possibly zero. Starting
from an entrance face and varying flight time sweeps out interior volume
with Jacobian equal to the speed at that face.
-/
namespace LeanQueueingTheory.Network.ServiceBox
open MeasureTheory Set Matrix
open scoped ENNReal

variable {n : ℕ}
abbrev Ages (n : ℕ) := Fin (n+1) → ℝ
abbrev Face (n : ℕ) := Fin n → ℝ
variable (v L : Ages n) (j : Fin (n+1))

def travel (x : Ages n) (t : ℝ) : Ages n := fun i => x i+v i*t

def start (j : Fin (n+1)) (y : Face n) : Ages n := j.insertNth 0 y

def chart (j : Fin (n+1)) (z : ℝ × Face n) := travel v (start j z.2) z.1

def box (L : Ages n) : Set (Ages n) := {x | ∀ i, 0 < x i ∧ x i < L i}

def patch (v L : Ages n) (j : Fin (n+1)) : Set (Ages n) :=
  {x | x ∈ box L ∧ 0 < v j ∧ ∀ i ≠ j, 0 < x i-v i*(x j/v j)}

theorem measurable_box : MeasurableSet (box L) := by
  unfold box
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_pi_apply (X := fun _ : Fin (n+1) => ℝ) i)).inter
    (measurableSet_lt (measurable_pi_apply i) (measurable_const (a := L i)))

theorem measurable_patch : MeasurableSet (patch v L j) := by
  apply (measurable_box L).inter
  apply MeasurableSet.inter (MeasurableSet.const _)
  change MeasurableSet {x : Ages n | ∀ i, i ≠ j → 0 < x i-v i*(x j/v j)}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (by fun_prop)

private def basisChart (v : Ages n) (j : Fin (n+1)) := (1 : Matrix _ _ ℝ).updateCol j v

private theorem basisChart_det : (basisChart v j).det = v j := by
  simpa [basisChart,Matrix.one_apply] using Matrix.det_updateCol_sum (1 : Matrix _ _ ℝ) j v

private theorem basisChart_action (z : ℝ × Face n) :
    (basisChart v j).toLin' ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm z) =
      chart v j z := by
  ext i
  change (∑ k, (basisChart v j) i k * (j.insertNth (α := fun _ => ℝ) z.1 z.2) k) = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  simp only [basisChart,Matrix.updateCol_self,Fin.insertNth_apply_same,chart,travel,start]
  by_cases hi : i = j
  · subst i
    rw [Fin.insertNth_apply_same,zero_add,Finset.sum_eq_zero,zero_add]
    intro k hk
    have e := Finset.ne_of_mem_erase hk
    simp [e,Ne.symm e]
  · have e (k) (hk : k ∈ Finset.univ.erase j) : ((1 : Matrix _ _ ℝ).updateCol j v) i k *
        (j.insertNth (α := fun _ => ℝ) z.1 z.2) k = if k=i then (j.insertNth (α := fun _ => ℝ) z.1 z.2) i else 0 := by
        by_cases he : k=i <;> simp_all [Matrix.updateCol_apply,eq_comm]
    rw [Finset.sum_congr rfl e]
    simp only [Finset.sum_ite_eq',Finset.mem_erase,Finset.mem_univ]
    have eq := Fin.exists_succAbove_eq hi
    obtain ⟨k,rfl⟩ := eq
    simp

@[fun_prop] theorem measurable_chart : Measurable (chart v j) := by
  rw [← show (fun z => (basisChart v j).toLin' ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm z)) =
      chart v j from funext (basisChart_action v j)]
  exact (basisChart v j).toLin'.continuous_of_finiteDimensional.measurable.comp (MeasurableEquiv.measurable _)

theorem chart_volume (hj : 0 < v j) :
    (volume : Measure (ℝ × Face n)).map (chart v j) = ENNReal.ofReal ((v j)⁻¹) • volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j
  have m := (basisChart v j).toLin'.continuous_of_finiteDimensional.measurable
  rw [← show (basisChart v j).toLin' ∘ e.symm = chart v j from funext (basisChart_action v j),
    ← Measure.map_map m e.symm.measurable,
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm.map_eq,
    Real.map_matrix_volume_pi_eq_smul_volume_pi ((basisChart_det v j).trans_ne hj.ne'),basisChart_det,
    abs_of_pos (inv_pos.mpr hj)]

theorem regular_times : ∀ᵐ x ∂(volume : Measure (Ages n)), ∀ i j : Fin (n+1),
    i ≠ j → 0 < v i → 0 < v j → x i/v i ≠ x j/v j := by
  simp only [ae_all_iff]
  intro i j hij hi _hj
  let d : (Ages n) →ₗ[ℝ] ℝ := (v i)⁻¹ • LinearMap.proj i - (v j)⁻¹ • LinearMap.proj j
  have proper : LinearMap.ker d ≠ ⊤ := by
    intro hh
    have he : (Pi.single i 1 : Ages n) ∈ LinearMap.ker d := hh ▸ Submodule.mem_top
    change (v i)⁻¹ * (Pi.single i 1 : Ages n) i - (v j)⁻¹ * (Pi.single i 1 : Ages n) j = 0 at he
    simp [Ne.symm hij,hi.ne'] at he
  apply ae_iff.mpr
  apply measure_mono_null _ (Measure.addHaar_submodule volume _ proper)
  intro x hx
  change (v i)⁻¹*x i-(v j)⁻¹*x j = 0
  exact sub_eq_zero.mpr (by simpa [div_eq_inv_mul] using not_ne_iff.mp hx)

theorem unique_patch (hv : ∀ i, 0 ≤ v i) (active : ∃ i, 0 < v i) :
    ∀ᵐ x ∂(volume : Measure (Ages n)), x ∈ box L → ∃! j, x ∈ patch v L j := by
  filter_upwards [regular_times v] with x htim
  intro hx
  let S := Finset.univ.filter fun i => 0 < v i
  have hs (i) : i ∈ S ↔ 0 < v i := by simp [S]
  obtain ⟨k,hk⟩ := active
  obtain ⟨j,hj,least⟩ := S.exists_min_image (fun i => x i/v i) ⟨k,(hs k).mpr hk⟩
  have vj := (hs j).mp hj
  have low (i) (hi : i ≠ j) (vi : 0 < v i) : x j/v j < x i/v i :=
    lt_of_le_of_ne (least i ((hs i).mpr vi)) (htim j i (Ne.symm hi) vj vi)
  refine ⟨j, ⟨hx,vj,fun i hi => ?_⟩, fun i h => ?_⟩
  · by_cases vi : 0 < v i
    · have := (lt_div_iff₀ vi).mp (low i hi vi)
      linarith [mul_comm (x j/v j) (v i)]
    · rw [le_antisymm (le_of_not_gt vi) (hv i),zero_mul,sub_zero]
      exact (hx i).1
  · by_contra ne
    have e := h.2.2 j (Ne.symm ne)
    have ctr := (lt_div_iff₀ vj).mp (show x i/v i < x j/v j from
      (lt_div_iff₀ vj).mpr (by linarith [mul_comm (x i/v i) (v j)]))
    have l := low i ne h.2.1
    exact (not_lt_of_ge ((lt_div_iff₀ vj).mpr ctr).le) l

def tube (v L : Ages n) (j : Fin (n+1)) : Set (ℝ × Face n) :=
  {z | 0 < z.1 ∧ (∀ i, 0 < z.2 i) ∧ chart v j z ∈ box L}

theorem chart_preimage (hj : 0 < v j) :
    (chart v j) ⁻¹' patch v L j = tube v L j := by
  ext ⟨t,y⟩
  have own : chart v j (t,y) j / v j = t := by simp [chart,travel,start,hj.ne']
  change (_ ∧ _ ∧ ∀ i ≠ j, 0 < chart v j (t,y) i-v i*(chart v j (t,y) j/v j)) ↔ _
  rw [own]
  constructor
  · rintro ⟨hb,_,hh⟩
    have tj := (hb j).1
    simp [chart,travel,start,hj] at tj
    refine ⟨tj,fun i => ?_,hb⟩
    simpa [chart,travel,start] using hh (j.succAbove i) (Fin.succAbove_ne j i)
  · rintro ⟨_,hy,hb⟩
    refine ⟨hb,hj,fun i hi => ?_⟩
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
    simpa [chart,travel,start] using hy k

theorem sweep_patch (hj : 0 < v j) :
    ENNReal.ofReal (v j) • ((volume.restrict (tube v L j)).map (chart v j)) =
      volume.restrict (patch v L j) := by
  rw [← chart_preimage v L j hj, ← Measure.restrict_map (measurable_chart v j)
    (measurable_patch v L j),chart_volume v j hj,Measure.restrict_smul,smul_smul,
    ENNReal.ofReal_inv_of_pos hj, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hj).ne' ENNReal.ofReal_ne_top,
    one_smul]

theorem sweep_box (hv : ∀ i, 0 ≤ v i) (active : ∃ i, 0 < v i) :
    (∑ j, ENNReal.ofReal (v j) • ((volume.restrict (tube v L j)).map (chart v j))) =
      volume.restrict (box L) := by
  have e (j) : ENNReal.ofReal (v j) • ((volume.restrict (tube v L j)).map (chart v j)) =
      volume.restrict (patch v L j) := by
    by_cases hj : 0 < v j
    · exact sweep_patch v L j hj
    · have empty : patch v L j = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => hj h.2.1
      simp [empty, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hj)]
  simp_rw [e]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_finsetSum_measure, ← lintegral_indicator (measurable_box L)]
  simp_rw [← lintegral_indicator (measurable_patch v L _)]
  rw [← lintegral_finsetSum _ fun i _ => hf.indicator (measurable_patch v L i)]
  apply lintegral_congr_ae
  filter_upwards [unique_patch v L hv active] with x hx
  by_cases h : x ∈ box L
  · obtain ⟨j,hj,uniq⟩ := hx h
    rw [indicator_of_mem h,Finset.sum_eq_single j,indicator_of_mem hj]
    · intro i _ ne
      exact indicator_of_notMem (fun hi => ne (uniq i hi)) _
    · simp
  · rw [indicator_of_notMem h,Finset.sum_eq_zero]
    intro i _
    exact indicator_of_notMem (fun (hi : x ∈ patch v L i) => h hi.1) _

end LeanQueueingTheory.Network.ServiceBox

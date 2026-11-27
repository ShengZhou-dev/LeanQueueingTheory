import LeanQueueingTheory.Network.ServiceFlight
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Occupation and conservation of service completion flux

The incoming face law chooses a fresh coordinate with weight equal to its
allocated speed. After the first completion, reflecting all ages inside their
service intervals gives exactly the same face law.
-/
namespace LeanQueueingTheory.Network.ServiceBox
open MeasureTheory Set
open scoped ENNReal
variable {n : ℕ}
variable (v L : Ages n)

private theorem tube_integral {j : Fin (n+1)} (hv : ∀ i, 0 ≤ v i) (hj : 0 < v j)
    {f : Ages n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in tube v L j, f (chart v j z)) =
      ∫⁻ y in faceBox L j, (∫⁻ t in Ioo 0 (flightTime v L (start j y)), f (chart v j (t,y))) := by
  have mt : MeasurableSet (tube v L j) := chart_preimage v L j hj ▸
    (measurable_chart v j) (measurable_patch v L j)
  let F := (tube v L j).indicator (fun z => f (chart v j z))
  have m : Measurable F := (hf.comp (measurable_chart v j)).indicator mt
  rw [← lintegral_indicator mt, ← lintegral_indicator (measurable_faceBox L j)]
  change (∫⁻ z, F z ∂(volume.prod volume)) = _
  rw [lintegral_prod_symm' _ m]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ faceBox L j
  · rw [indicator_of_mem hy, ← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro t
    change (tube v L j).indicator _ (t,y) = _
    by_cases ht : t ∈ Ioo 0 (flightTime v L (start j y))
    · rw [indicator_of_mem ((tube_iff v L j hv hj t y).mpr ⟨hy,ht⟩),indicator_of_mem ht]
    · rw [indicator_of_notMem (fun h => ht (((tube_iff v L j hv hj t y).mp h).2)),indicator_of_notMem ht]
  · simp [F,tube_iff v L j hv hj,hy]

noncomputable def flux (v L : Ages n) : Measure (Ages n) :=
  ∑ j, ENNReal.ofReal (v j) • (volume.restrict (faceBox L j)).map (start j)

theorem flux_integral {f : Ages n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂flux v L) = ∑ j, ENNReal.ofReal (v j)*(∫⁻ y in faceBox L j, f (start j y)) := by
  simp only [flux,lintegral_finsetSum_measure,lintegral_smul_measure,smul_eq_mul,
    lintegral_map hf (measurable_start _)]

theorem occupation (hv : ∀ i, 0 ≤ v i) (ha : (running v).Nonempty) {f : Ages n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in box L, f x) =
      ∫⁻ z, (∫⁻ t in Ioo 0 (flightTime v L z), f (travel v z t)) ∂flux v L := by
  have m : Measurable fun z : Ages n => ∫⁻ t in Ioo 0 (flightTime v L z), f (travel v z t) := by
    simp_rw [← lintegral_indicator measurableSet_Ioo]
    apply Measurable.lintegral_prod_right' (f := fun p : Ages n × ℝ => (Ioo 0 (flightTime v L p.1)).indicator (fun t => f (travel v p.1 t)) p.2)
    have mt : MeasurableSet {p : Ages n × ℝ | 0 < p.2 ∧ p.2 < flightTime v L p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd ((measurable_flightTime v L).comp measurable_fst))
    exact (hf.comp (show Measurable (fun p : Ages n × ℝ => travel v p.1 p.2) by unfold travel; fun_prop)).indicator mt
  rw [flux_integral v L m, ← sweep_box v L hv (ha.imp fun i h => (mem_running v i).mp h)]
  simp only [lintegral_finsetSum_measure,lintegral_smul_measure,smul_eq_mul,lintegral_map hf (measurable_chart ..)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : 0 < v j
  · exact congrArg (ENNReal.ofReal (v j)*·) (tube_integral v L hv hj hf)
  · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hj)]

private theorem boundary_support (hp : ∀ i, 0 < L i) (ha : (running v).Nonempty) :
    ∀ᵐ z ∂flux v L, clock v z = 0 ∧ 0 < flightTime v L z := by
  rw [flux, ae_finsetSum_measure_iff]
  intro j _
  by_cases hj : 0 < v j
  · apply Measure.ae_smul_measure
    apply (ae_map_iff (measurable_start j).aemeasurable _).mpr
    · filter_upwards [ae_restrict_mem (measurable_faceBox L j)] with y hy
      exact ⟨clock_start v L j hy hj, flight_pos v L j hp ha hy⟩
    · exact (measurableSet_eq_fun (continuous_clock v).measurable measurable_const).inter
        (measurableSet_lt measurable_const (measurable_flightTime v L))
  · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hj)]

theorem reflect_box {f : Ages n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in box L, f (reflect L x)) = ∫⁻ x in box L, f x := by
  have pres : MeasurePreserving (reflect L) volume volume := volume_preserving_pi fun i =>
    (volume : Measure ℝ).measurePreserving_sub_left (L i)
  have cut : reflect L ⁻¹' box L = box L := by
    ext x
    change (∀ i, 0 < L i-x i ∧ L i-x i < L i) ↔ ∀ i, 0 < x i ∧ x i < L i
    apply forall_congr' fun i => by constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have e : (volume.restrict (box L)).map (reflect L) = volume.restrict (box L) := by
    conv_lhs => rw [← cut]
    rw [← Measure.restrict_map pres.measurable (measurable_box L),pres.map_eq]
  rw [← lintegral_map hf pres.measurable,e]

/-- Restoring the orientation of service at the outgoing face is accomplished
by reflecting ages to residuals. The completed job then has age zero. -/
theorem exit_flux (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, 0 < L i) (ha : (running v).Nonempty) :
    (flux v L).map (fun z => entrance v (reflect L z)) = flux v L := by
  have mr : Measurable (reflect L) := measurable_const.sub measurable_id
  let span := fun x => clock v x + flightTime v L x
  have ms : Measurable span := (continuous_clock v).measurable.add (measurable_flightTime v L)
  apply Measure.ext_of_lintegral
  intro f hf
  let F := fun x => f (entrance v x)/ENNReal.ofReal (span x)
  have mF : Measurable F := (hf.comp (measurable_entrance v)).div ms.ennreal_ofReal
  have mF' : Measurable (fun x => F (reflect L x)) := mF.comp mr
  have sp (z) (t : ℝ) : span (travel v z t) = span z := by
    dsimp only [span]; rw [clock_travel v ha,exit_time_travel v L ha]; ring
  have sr (z) : span (reflect L z) = span z := by simp [span,flightTime,reflect,add_comm]
  have fiber (z) (hz : clock v z = 0 ∧ 0 < flightTime v L z) (a : ℝ≥0∞) :
      (∫⁻ _t in Ioo 0 (flightTime v L z), a/ENNReal.ofReal (span z)) = a := by
    rw [lintegral_const,Measure.restrict_apply_univ, Real.volume_Ioo,sub_zero,
      show span z = flightTime v L z by simp [span,hz.1],div_eq_mul_inv,mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hz.2).ne' ENNReal.ofReal_ne_top,mul_one]
  have b := boundary_support v L hp ha
  have direct : (∫⁻ x in box L, F x) = ∫⁻ z, f z ∂flux v L := by
    rw [occupation v L hv ha mF]
    apply lintegral_congr_ae
    filter_upwards [b] with z hz
    have ez : entrance v z = z := by ext; simp [entrance,hz.1,travel]
    simpa only [F,entrance_travel v ha,sp,ez] using
      fiber z hz (f z)
  have back : (∫⁻ x in box L, F (reflect L x)) = ∫⁻ z, f (entrance v (reflect L z)) ∂flux v L := by
    rw [occupation v L hv ha mF']
    apply lintegral_congr_ae
    filter_upwards [b] with z hz
    simpa only [F,reflect_travel,entrance_travel v ha,sp,sr] using fiber z hz (f (entrance v (reflect L z)))
  rw [lintegral_map hf (show Measurable (fun z => entrance v (reflect L z)) from (measurable_entrance v).comp mr), ← back,reflect_box L mF,direct]

end LeanQueueingTheory.Network.ServiceBox

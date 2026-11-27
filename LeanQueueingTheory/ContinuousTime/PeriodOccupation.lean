import LeanQueueingTheory.ContinuousTime.StationaryLittle

/-! # Occupation and completion intensity of stationary marked periods

The label at inspection can differ from the label at completion. For a
single server, apply the result to its vacation, setup, or service periods
separately. This gives (7.6.55–57) and (7.6.93–95) for either batch policy.
-/
namespace LeanQueueingTheory.ContinuousTime.StationaryLittle
open MeasureTheory Set
open scoped NNReal ENNReal

def finishes (t : ℝ) : Set Marked := (fun z => z.1 + (z.2 : ℝ)) ⁻¹' Ioc t (t+1)

theorem finishes_measurable (t : ℝ) : MeasurableSet (finishes t) :=
  (measurable_fst.add (by fun_prop)) measurableSet_Ioc

/-- Shifting each start by its own (possibly dependent) duration preserves
the total intensity of completions of this mode. -/
theorem completion_intensity (M : Measure Marked) [IsLocallyFiniteMeasure M.fst]
    (hs : Stationary M) (hf : markIntensity M univ ≠ ⊤) (t : ℝ) :
    M (finishes t) = markIntensity M univ := by
  have : IsFiniteMeasure (markIntensity M) := ⟨hf.lt_top⟩
  calc
    M (finishes t) = (volume.prod (markIntensity M)) (finishes t) :=
      congrArg (· (finishes t)) (factor M hs)
    _ = _ := by
      rw [Measure.prod_apply_symm (finishes_measurable t)]
      have sectionMass (w : ℝ≥0) : volume ((fun u : ℝ => (u,w)) ⁻¹' finishes t) = 1 := by
        have he : (fun u : ℝ => (u,w)) ⁻¹' finishes t = Ioc (t-w) (t+1-w) := by
          ext u
          change (t < u+w ∧ u+w ≤ t+1) ↔ t-w < u ∧ u ≤ t+1-w
          constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
        rw [he,Real.volume_Ioc]
        simp
      simp_rw [sectionMass]
      simp

/-- A version of the residual-duration density on the nonnegative half-line.
Its value at zero is the completion intensity for positive-duration periods. -/
noncomputable def residualDensity (M : Measure Marked) (r : ℝ) :=
  markIntensity M {w : ℝ≥0 | r ≤ (w : ℝ) ∧ 0 < w}

theorem residual_window (M : Measure Marked) [IsLocallyFiniteMeasure M.fst] (hs : Stationary M)
    (hf : markIntensity M univ ≠ ⊤) (t h : ℝ) :
    M {z | z.1 ≤ t ∧ t < z.1 + (z.2 : ℝ) ∧ z.1 + z.2 ≤ t+h} =
      ∫⁻ r in Ioc 0 h, residualDensity M r := by
  let ν := markIntensity M
  have : IsFiniteMeasure ν := ⟨hf.lt_top⟩
  let D : Set Marked := {z | z.1 ≤ t ∧ t < z.1 + (z.2 : ℝ) ∧ z.1 + z.2 ≤ t+h}
  let E : Set Marked := {z | z.1 ∈ Ioc 0 h ∧ z.1 ≤ (z.2 : ℝ) ∧ 0 < z.2}
  have md : MeasurableSet D := (measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_lt measurable_const (measurable_fst.add (by fun_prop))).inter
      (measurableSet_le (measurable_fst.add (by fun_prop)) measurable_const))
  have me : MeasurableSet E := (measurable_fst measurableSet_Ioc).inter
    ((measurableSet_le measurable_fst (by fun_prop)).inter (measurableSet_lt measurable_const (by fun_prop)))
  calc
    M D = (volume.prod ν) D := congrArg (· D) (factor M hs)
    _ = (volume.prod ν) E := by
      rw [Measure.prod_apply_symm md,Measure.prod_apply_symm me]
      apply lintegral_congr
      intro w
      have d : (fun u : ℝ => (u,w)) ⁻¹' D = Ioc (t-w) (min t (t+h-w)) := by
        ext u
        change (u ≤ t ∧ t < u+w ∧ u+w ≤ t+h) ↔ t-w < u ∧ u ≤ min t (t+h-w)
        rw [le_min_iff]; grind
      have e : (fun u : ℝ => (u,w)) ⁻¹' E = Ioc 0 (min h (w : ℝ)) := by
        ext u
        change ((0 < u ∧ u ≤ h) ∧ u ≤ (w : ℝ) ∧ 0 < w) ↔ 0 < u ∧ u ≤ min h (w : ℝ)
        rw [le_min_iff]
        have hh : 0 < w ↔ 0 < (w : ℝ) := Iff.rfl
        grind
      rw [d,e,Real.volume_Ioc,Real.volume_Ioc]
      congr 1
      grind
    _ = _ := by
      rw [Measure.prod_apply me,←lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro r
      by_cases hr : r ∈ Ioc 0 h
      · simp [E,hr,hr.1,hr.2,ν,residualDensity,Set.indicator]
      · simp [E,hr,show ¬(0 < r ∧ r ≤ h) from hr,Set.indicator]

theorem density_zero_eq_ends (M : Measure Marked) [IsLocallyFiniteMeasure M.fst] (hs : Stationary M)
    (hf : markIntensity M univ ≠ ⊤) (positive : markIntensity M {0} = 0) (t : ℝ) :
    residualDensity M 0 = M (finishes t) := by
  rw [completion_intensity _ hs hf]
  have hz : {w : ℝ≥0 | 0 ≤ (w : ℝ) ∧ 0 < w} = ({0} : Set ℝ≥0)ᶜ := by
    ext w; simp [pos_iff_ne_zero]
  rw [residualDensity,hz,measure_compl (measurableSet_singleton _) (positive.trans_ne (by simp)),positive,tsub_zero]

theorem occupation_by_ends (M : Measure Marked) [IsLocallyFiniteMeasure M.fst] (hs : Stationary M)
    (hf : markIntensity M univ ≠ ⊤) (t : ℝ) :
    M (present t) = (∫⁻ w : ℝ≥0, (w : ℝ≥0∞) ∂palm M) * M (finishes t) := by
  rw [completion_intensity _ hs hf,mul_comm]
  by_cases h : markIntensity M univ = 0
  · have hz := Measure.measure_univ_eq_zero.mp h
    have hzM : M = 0 := by simpa [hz] using factor M hs
    rw [h,zero_mul,hzM]; rfl
  · exact little M hs h hf t

/-- Summing queue-length and arrival-phase marginals. The two families may
use different labels and may retain randomness beyond start and duration;
forgetting either set of labels yields the same unlabelled period measure. -/
theorem occupation_completion {I J : Type*} [Fintype I] [Fintype J]
    (M : Measure Marked) [IsLocallyFiniteMeasure M.fst] (hs : Stationary M)
    (hf : markIntensity M univ ≠ ⊤) (t : ℝ) (atTime : I → Measure Marked) (atEnd : J → Measure Marked)
    (ht : ∑ i, atTime i = M) (he : ∑ j, atEnd j = M) :
    (∑ i, atTime i (present t)) =
      (∫⁻ w : ℝ≥0, (w : ℝ≥0∞) ∂palm M) * ∑ j, atEnd j (finishes t) := by
  have ht' := congrArg (fun m : Measure Marked => m (present t)) ht
  have he' := congrArg (fun m : Measure Marked => m (finishes t)) he
  simp only [Measure.finsetSum_apply] at ht' he'
  rw [ht',he',occupation_by_ends _ hs hf]

end LeanQueueingTheory.ContinuousTime.StationaryLittle

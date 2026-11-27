import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic

/-! # Stationary Little identity for marked arrivals on the whole time axis
The mean arrival measure is invariant under shifts of time with marks fixed.
Restricting arrivals to (0,1] defines their typical (Palm) sojourn law.
Haar uniqueness yields the product form of the mean measure. Tonelli then
identifies the expected population at every instant, allowing infinite means.
-/
namespace LeanQueueingTheory.ContinuousTime.StationaryLittle
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

abbrev Marked := ℝ × ℝ≥0
def unitWindow : Set ℝ := Ioc 0 1

variable {α : Type*} [MeasurableSpace α]

noncomputable def timeSlice (M : Measure (ℝ × α)) (B : Set α) : Measure ℝ :=
  ((M.restrict (univ ×ˢ B)).map Prod.fst)

noncomputable def markIntensity (M : Measure (ℝ × α)) : Measure α :=
  (M.restrict (unitWindow ×ˢ univ)).map Prod.snd

theorem slice_apply (M : Measure (ℝ × α)) (B : Set α) {A : Set ℝ} (hA : MeasurableSet A) :
    timeSlice M B A = M (A ×ˢ B) := by
  rw [timeSlice,Measure.map_apply measurable_fst hA,Measure.restrict_apply (measurable_fst hA)]
  congr 1
  ext z
  simp

theorem mark_apply (M : Measure (ℝ × α)) {B : Set α} (hB : MeasurableSet B) :
    markIntensity M B = M (unitWindow ×ˢ B) := by
  rw [markIntensity,Measure.map_apply measurable_snd hB,Measure.restrict_apply (measurable_snd hB)]
  congr 1
  ext z
  simp [and_comm]

/-- Stationarity at the level of the marked first moment. -/
def Stationary (M : Measure (ℝ × α)) : Prop := ∀ (s : ℝ) (A : Set ℝ) (B : Set α),
    MeasurableSet A → MeasurableSet B → M (((s+·) ⁻¹' A) ×ˢ B) = M (A ×ˢ B)

theorem factor (M : Measure (ℝ × α)) [IsLocallyFiniteMeasure M.fst] (hs : Stationary M) :
    M = volume.prod (markIntensity M) := by
  have hwin : M (unitWindow ×ˢ (univ : Set α)) < ⊤ := by
    have hh := (isCompact_Icc (α := ℝ) (a := 0) (b := 1)).measure_lt_top (μ := M.fst)
    apply lt_of_le_of_lt _ hh
    rw [Measure.fst_apply measurableSet_Icc]
    exact measure_mono fun z hz => ⟨hz.1.1.le,hz.1.2⟩
  have : IsFiniteMeasure (markIntensity M) := ⟨by rwa [mark_apply _ MeasurableSet.univ]⟩
  symm
  apply Measure.prod_eq
  intro A B hA hB
  let ν := timeSlice M B
  have hl : ν ≤ M.fst := by
    apply Measure.le_iff.mpr
    intro A hA
    rw [show ν A = M (A ×ˢ B) from slice_apply _ _ hA, Measure.fst_apply hA]
    exact measure_mono fun _ hz => hz.1
  let : IsLocallyFiniteMeasure ν := Measure.isLocallyFiniteMeasure_of_le hl
  let : ν.IsAddLeftInvariant := ⟨fun s => by
    ext A hA
    rw [Measure.map_apply (measurable_const_add s) hA]
    exact (slice_apply _ _ ((measurable_const_add s) hA)).trans ((hs s A B hA hB).trans
      (slice_apply _ _ hA).symm)⟩
  obtain ⟨c,hh⟩ : ∃ c : ℝ≥0, ν = c • (volume : Measure ℝ) :=
    ⟨_,Measure.isAddLeftInvariant_eq_smul ν volume⟩
  have unit : volume unitWindow = 1 := by simp [unitWindow]
  have hu := congrArg (fun μ : Measure ℝ => μ unitWindow) hh
  change ν unitWindow = (c : ℝ≥0∞) * volume unitWindow at hu
  rw [unit,mul_one] at hu
  have ha := congrArg (fun μ : Measure ℝ => μ A) hh
  change ν A = (c : ℝ≥0∞) * volume A at ha
  rw [←slice_apply M B hA, mark_apply M hB, ←slice_apply M B (show MeasurableSet unitWindow from measurableSet_Ioc)]
  change ν A = volume A * ν unitWindow
  rw [ha, hu]
  exact mul_comm ..

noncomputable def palm (M : Measure Marked) : Measure ℝ≥0 :=
  (markIntensity M univ)⁻¹ • markIntensity M

theorem palm_probability (M : Measure Marked) (h₀ : markIntensity M univ ≠ 0)
    (hf : markIntensity M univ ≠ ⊤) : IsProbabilityMeasure (palm M) := by
  constructor
  simp [palm, ENNReal.inv_mul_cancel h₀ hf]

def present (t : ℝ) : Set Marked := {z | z.1 ≤ t ∧ t < z.1+(z.2 : ℝ)}

theorem present_measurable (t : ℝ) : MeasurableSet (present t) :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const (measurable_fst.add (by fun_prop)))

theorem little (M : Measure Marked) [IsLocallyFiniteMeasure M.fst]
    (hs : Stationary M) (h₀ : markIntensity M univ ≠ 0) (hf : markIntensity M univ ≠ ⊤) (t : ℝ) :
    M (present t) = markIntensity M univ * ∫⁻ w : ℝ≥0, (w : ℝ≥0∞) ∂palm M := by
  have : IsFiniteMeasure (markIntensity M) := ⟨hf.lt_top⟩
  rw [palm, lintegral_smul_measure, smul_eq_mul, ←mul_assoc, ENNReal.mul_inv_cancel h₀ hf, one_mul]
  calc
    M (present t) = (volume.prod (markIntensity M)) (present t) := congrArg (· (present t)) (factor M hs)
    _ = _ := by
      rw [Measure.prod_apply_symm (present_measurable t)]
      apply lintegral_congr
      intro w
      have he : (fun u : ℝ => (u,w)) ⁻¹' present t = Ioc (t-(w : ℝ)) t := by
        ext u
        change (u ≤ t ∧ t < u+w) ↔ t-w < u ∧ u ≤ t
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      rw [he,Real.volume_Ioc]
      simp

/-- For a kernel of sample-wise marked arrival counts the left side is the
actual expected number present, summed over arrivals before the observation. -/
theorem expected_population {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : Kernel Ω Marked) [IsLocallyFiniteMeasure (K ∘ₘ P).fst] (hs : Stationary (K ∘ₘ P))
    (h₀ : markIntensity (K ∘ₘ P) univ ≠ 0) (hf : markIntensity (K ∘ₘ P) univ ≠ ⊤) (t : ℝ) :
    (∫⁻ ω, K ω (present t) ∂P) = markIntensity (K ∘ₘ P) univ *
      ∫⁻ w : ℝ≥0, (w : ℝ≥0∞) ∂palm (K ∘ₘ P) := by
  rw [←Measure.bind_apply (present_measurable t) K.aemeasurable]
  exact little _ hs h₀ hf t

end LeanQueueingTheory.ContinuousTime.StationaryLittle

import LeanQueueingTheory.ContinuousTime.StationaryLittle
import LeanQueueingTheory.ContinuousTime.EquilibriumInterval
import Mathlib.Data.Int.ConditionallyCompleteOrder

/-! # Fixed-time recurrence laws of a stationary simple point process

Enumerate a locally finite two-sided stream in time order. The index of the
interval covering the observation can depend on the entire sample. Stationarity
of the mean measure marked by the *next* gap suffices. The proof uses neither
independence of consecutive gaps nor a limiting interchange. -/
namespace LeanQueueingTheory.ContinuousTime.StationaryRecurrence
open MeasureTheory ProbabilityTheory Set StationaryLittle
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

structure Stream (Ω : Type*) [MeasurableSpace Ω] where
  time : ℤ → Ω → ℝ
  measurable_time : ∀ i, Measurable (time i)
  ordered : ∀ ω, StrictMono (fun i => time i ω)
  past : ∀ ω t, ∃ i, time i ω ≤ t
  future : ∀ ω t, ∃ i, t < time i ω

namespace Stream
variable (S : Stream Ω)

noncomputable def index (t : ℝ) (ω : Ω) : ℤ := sSup {i | S.time i ω ≤ t}

theorem index_spec (t : ℝ) (ω : Ω) :
    S.time (S.index t ω) ω ≤ t ∧ t < S.time (S.index t ω + 1) ω := by
  obtain ⟨j,hj⟩ := S.future ω t
  have hb : BddAbove {i | S.time i ω ≤ t} :=
    ⟨j, fun i hi => ((S.ordered ω).le_iff_le).mp (hi.trans hj.le)⟩
  refine ⟨Int.csSup_mem (S.past ω t) hb, lt_of_not_ge (fun hn => ?_)⟩
  have h : S.index t ω + 1 ≤ S.index t ω := le_csSup hb hn
  omega

theorem index_eq (t : ℝ) (ω : Ω) (i : ℤ) :
    S.index t ω = i ↔ S.time i ω ≤ t ∧ t < S.time (i+1) ω := by
  constructor
  · rintro rfl
    exact S.index_spec t ω
  · rintro ⟨hl,hr⟩
    have h := S.index_spec t ω
    have h₁ := (S.ordered ω).lt_iff_lt.mp (h.1.trans_lt hr)
    have h₂ := (S.ordered ω).lt_iff_lt.mp (hl.trans_lt h.2)
    omega

theorem measurable_index (t : ℝ) : Measurable (S.index t) := by
  apply measurable_to_countable'
  intro i
  change MeasurableSet {ω | S.index t ω = i}
  simp_rw [S.index_eq]
  exact (measurableSet_le (S.measurable_time i) measurable_const).inter
    (measurableSet_lt measurable_const (S.measurable_time (i+1)))

noncomputable def mark (i : ℤ) (ω : Ω) : Marked :=
  (S.time i ω, (S.time (i+1) ω - S.time i ω).toNNReal)

theorem mark_measurable (i : ℤ) : Measurable (S.mark i) :=
  (S.measurable_time i).prodMk (((S.measurable_time (i+1)).sub (S.measurable_time i)).real_toNNReal)

theorem gap_eq (i : ℤ) (ω : Ω) : ((S.mark i ω).2 : ℝ) = S.time (i+1) ω - S.time i ω :=
  Real.coe_toNNReal _ (sub_nonneg.mpr ((S.ordered ω).monotone (by omega)))

noncomputable def mean (P : Measure Ω) : Measure Marked := Measure.sum fun i => P.map (S.mark i)

def position (t : ℝ) (z : Marked) : ℝ × ℝ := (t-z.1, z.2)

theorem position_measurable (t : ℝ) : Measurable (position t) :=
  (measurable_const.sub measurable_fst).prodMk (by fun_prop [position])

noncomputable def observed (t : ℝ) (ω : Ω) : ℝ × ℝ :=
  position t (S.mark (S.index t ω) ω)

theorem observed_measurable (t : ℝ) : Measurable (S.observed t) :=
  (position_measurable t).comp <| (measurable_from_prod_countable_right (f := fun z : ℤ × Ω => S.mark z.1 z.2)
    fun i => S.mark_measurable i).comp ((S.measurable_index t).prodMk measurable_id)

/-- Measuring the unique covering interval is the same as counting every
marked epoch whose interval covers the observation and satisfies the test. -/
theorem observation_count (P : Measure Ω) (t : ℝ) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    P.map (S.observed t) B = S.mean P (present t ∩ position t ⁻¹' B) := by
  classical
  let A := fun i => S.mark i ⁻¹' (present t ∩ position t ⁻¹' B)
  have hm := (present_measurable t).inter (position_measurable t hB)
  have ha (i : ℤ) (ω : Ω) : ω ∈ A i ↔ S.index t ω = i ∧ S.observed t ω ∈ B := by
    have he : S.mark i ω ∈ present t ↔ S.index t ω = i := by
      rw [S.index_eq]
      change (_ ≤ _ ∧ t < S.time i ω + ((S.mark i ω).2 : ℝ)) ↔ _
      rw [S.gap_eq, add_sub_cancel]
      rfl
    change (_ ∧ _) ↔ _
    rw [he]
    exact and_congr_right fun hh => by simp [observed,hh]
  have hd : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hij
    exact disjoint_left.mpr fun ω hi hj => hij (((ha i ω).mp hi).1.symm.trans ((ha j ω).mp hj).1)
  have hu : S.observed t ⁻¹' B = ⋃ i, A i := by
    ext ω
    simp [ha]
  rw [Measure.map_apply (S.observed_measurable t) hB, hu,
    measure_iUnion hd (fun i => S.mark_measurable i hm),mean,Measure.sum_apply _ hm]
  exact tsum_congr fun i => (Measure.map_apply (S.mark_measurable i) hm).symm

noncomputable def gapIntensity (P : Measure Ω) : Measure ℝ :=
  (markIntensity (S.mean P)).map (NNReal.toReal)

/-- In position-length coordinates the fixed-time joint law is exactly
Lebesgue measure times gap intensity restricted to positions inside a gap. -/
theorem observation_law (P : Measure Ω) [IsLocallyFiniteMeasure (S.mean P).fst]
    (hs : Stationary (S.mean P)) (t : ℝ) :
    P.map (S.observed t) = (volume.prod (S.gapIntensity P)).restrict EquilibriumInterval.region := by
  have hf : IsFiniteMeasure (markIntensity (S.mean P)) := by
    constructor
    rw [mark_apply _ MeasurableSet.univ]
    apply lt_of_le_of_lt _ ((isCompact_Icc (α := ℝ) (a := 0) (b := 1)).measure_lt_top (μ := (S.mean P).fst))
    rw [Measure.fst_apply measurableSet_Icc]
    exact measure_mono fun _ hz => ⟨hz.1.1.le,hz.1.2⟩
  have hp : MeasurePreserving (position t) (volume.prod (markIntensity (S.mean P)))
      (volume.prod (S.gapIntensity P)) :=
    (volume.measurePreserving_sub_left t).prod (MeasurePreserving.mk (by fun_prop : Measurable NNReal.toReal) rfl)
  have hm : MeasurableSet EquilibriumInterval.region :=
    (measurableSet_le measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
  ext B hB
  rw [S.observation_count P t hB, factor _ hs,Measure.restrict_apply hB,
    ← hp.measure_preimage (hB.inter hm).nullMeasurableSet]
  congr 1
  ext z
  change (_ ≤ t ∧ t < _ + _) ∧ _ ↔ _ ∧ 0 ≤ t-z.1 ∧ t-z.1 < (z.2 : ℝ)
  grind
/-- The interarrival law sampled at an epoch, normalized per unit of time. -/
noncomputable def palmGap (P : Measure Ω) : Measure ℝ :=
  ((S.gapIntensity P) univ)⁻¹ • S.gapIntensity P

theorem palmGap_probability (P : Measure Ω)
    (h₀ : S.gapIntensity P univ ≠ 0) (hf : S.gapIntensity P univ ≠ ⊤) :
    IsProbabilityMeasure (S.palmGap P) := by
  constructor
  simp [palmGap, ENNReal.inv_mul_cancel h₀ hf]

theorem observation_palm (P : Measure Ω) [IsLocallyFiniteMeasure (S.mean P).fst]
    (hs : Stationary (S.mean P)) (h₀ : S.gapIntensity P univ ≠ 0)
    (hf : S.gapIntensity P univ ≠ ⊤) (t : ℝ) :
    P.map (S.observed t) = S.gapIntensity P univ • EquilibriumInterval.occupation (S.palmGap P) := by
  let := S.palmGap_probability P h₀ hf
  have he : S.gapIntensity P = S.gapIntensity P univ • S.palmGap P := by
    rw [palmGap, smul_smul, ENNReal.mul_inv_cancel h₀ hf, one_smul]
  rw [S.observation_law P hs t, EquilibriumInterval.occupation]
  conv_lhs => rw [he, Measure.prod_smul_right, Measure.restrict_smul]

/-- The intensity times the Palm mean interarrival time equals one. -/
theorem reciprocal_mean (P : Measure Ω) [IsProbabilityMeasure P]
    [IsLocallyFiniteMeasure (S.mean P).fst] (hs : Stationary (S.mean P))
    (h₀ : S.gapIntensity P univ ≠ 0) (hf : S.gapIntensity P univ ≠ ⊤) :
    S.gapIntensity P univ * ∫⁻ w, ENNReal.ofReal w ∂S.palmGap P = 1 := by
  let := S.palmGap_probability P h₀ hf
  simpa [Measure.map_apply (S.observed_measurable 0) MeasurableSet.univ,
    EquilibriumInterval.total_occupation] using
    (congrArg (fun ν : Measure (ℝ × ℝ) => ν univ) (S.observation_palm P hs h₀ hf 0)).symm

/-- Both actual recurrence times have the integrated Palm tail CDF, for every
fixed observation time and every threshold, including atoms of the gap law. -/
theorem recurrence_cdfs (P : Measure Ω) [IsProbabilityMeasure P]
    [IsLocallyFiniteMeasure (S.mean P).fst] (hs : Stationary (S.mean P))
    (h₀ : S.gapIntensity P univ ≠ 0) (hf : S.gapIntensity P univ ≠ ⊤) (t x : ℝ) :
    let H := (S.gapIntensity P univ * ∫⁻ u in Icc 0 x, S.palmGap P (Ioi u)).toReal
    cdf (P.map (fun ω => (S.observed t ω).1)) x = H ∧
      cdf (P.map (fun ω => (S.observed t ω).2 - (S.observed t ω).1)) x = H := by
  let := S.palmGap_probability P h₀ hf
  have eval (f : ℝ × ℝ → ℝ) (hm : Measurable f) :
      cdf (P.map (f ∘ S.observed t)) x =
        (S.gapIntensity P univ * EquilibriumInterval.occupation (S.palmGap P) (f ⁻¹' Iic x)).toReal := by
    let := Measure.isProbabilityMeasure_map (μ := P) (hm.comp (S.observed_measurable t)).aemeasurable
    rw [cdf_eq_real, measureReal_def, ← Measure.map_map hm (S.observed_measurable t),
      Measure.map_apply hm measurableSet_Iic, S.observation_palm P hs h₀ hf t]
    rfl
  exact ⟨(eval _ measurable_fst).trans (by rw [EquilibriumInterval.age_occupation]),
    (eval (fun z => z.2 - z.1) (measurable_snd.sub measurable_fst)).trans (by rw [EquilibriumInterval.residual_occupation,
      EquilibriumInterval.age_occupation])⟩
end Stream
end LeanQueueingTheory.ContinuousTime.StationaryRecurrence

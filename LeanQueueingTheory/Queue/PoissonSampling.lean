import LeanQueueingTheory.Queue.PoissonDrain
import LeanQueueingTheory.ContinuousTime.StationaryRecurrence
import Mathlib.Probability.HasLaw

/-! # Sampling a stationary queue with fresh exponential arrival gaps

The state in each interarrival interval is a measurable function of its
initial marked state and elapsed time. The next gap is independent of that
state under the typical-arrival law. Count the unique interval containing
the observation instant, then integrate its location by translation invariance.
-/
namespace LeanQueueingTheory.Queue.PoissonSampling
open MeasureTheory ProbabilityTheory Set ContinuousTime.StationaryLittle ContinuousTime.StationaryRecurrence
open scoped NNReal ENNReal
variable {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
  (S : Stream Ω) (Z : ℤ → Ω → A) (mZ : ∀ i,Measurable (Z i))

abbrev Mark (A : Type*) := ℝ × (A × ℝ)
def mark (i : ℤ) (w : Ω) : Mark A := (S.time i w,Z i w,S.time (i+1) w-S.time i w)
noncomputable def events (P : Measure Ω) : Measure (Mark A) := Measure.sum fun i => P.map (mark S Z i)
include mZ in
theorem mark_meas (i : ℤ) : Measurable (mark S Z i) :=
  (S.measurable_time i).prodMk ((mZ i).prodMk ((S.measurable_time (i+1)).sub (S.measurable_time i)))

variable (F : A × ℝ → E) (mF : Measurable F)
noncomputable def atTime (t : ℝ) (w : Ω) := F (Z (S.index t w) w,t-S.time (S.index t w) w)
private def covering (t : ℝ) (D : Set E) : Set (Mark A) :=
  {z | t-z.1∈Ico 0 z.2.2 ∧ F (z.2.1,t-z.1)∈D}

include mF in
private theorem covering_meas (t : ℝ) {D : Set E} (hD : MeasurableSet D) : MeasurableSet (covering F t D) := by
  have dur : Measurable (fun z : Mark A => t-z.1) := measurable_const.sub measurable_fst
  exact ((measurableSet_le measurable_const dur).inter (measurableSet_lt dur (measurable_snd.comp measurable_snd))).inter
    ((mF.comp ((measurable_fst.comp measurable_snd).prodMk dur)) hD)

include mZ mF in
theorem atTime_meas (t : ℝ) : Measurable (atTime S Z F t) := by
  have choose (f : ℤ → Ω → A) (mf : ∀ i,Measurable (f i)) : Measurable (fun w => f (S.index t w) w) :=
    (measurable_from_prod_countable_right (f := fun p : ℤ × Ω => f p.1 p.2) mf).comp ((S.measurable_index t).prodMk measurable_id)
  have time : Measurable (fun w => S.time (S.index t w) w) :=
    (measurable_from_prod_countable_right (f := fun p : ℤ × Ω => S.time p.1 p.2) S.measurable_time).comp ((S.measurable_index t).prodMk measurable_id)
  exact mF.comp ((choose Z mZ).prodMk (measurable_const.sub time))

include mZ mF in
theorem count_covering (P : Measure Ω) (t : ℝ) {D : Set E} (hD : MeasurableSet D) :
    P.map (atTime S Z F t) D=events S Z P (covering F t D) := by
  let U (i : ℤ):=mark S Z i ⁻¹' covering F t D
  have hm := covering_meas F mF t hD
  have iff' (i : ℤ) (w : Ω) : w∈U i ↔ S.index t w=i ∧ atTime S Z F t w∈D := by
    have cov : t-S.time i w∈Ico 0 (S.time (i+1) w-S.time i w) ↔ S.index t w=i := by
      rw [S.index_eq]; change (0 ≤ _ ∧ _ < _) ↔ _; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
    change (_∈Ico _ _ ∧ _) ↔ _
    dsimp only [mark]
    rw [cov]; exact and_congr_right (fun eq => by simp [atTime,eq])
  have dis : Pairwise fun i j => Disjoint (U i) (U j) :=
    fun _ _ ne => disjoint_left.mpr fun w a b => ne (((iff' _ w).mp a).1.symm.trans ((iff' _ w).mp b).1)
  have union : (atTime S Z F t) ⁻¹' D=⋃ i,U i := by ext w; simp [iff']
  rw [Measure.map_apply (atTime_meas S Z mZ F mF t) hD,union,
    measure_iUnion dis (fun i => mark_meas S Z mZ i hm),events,Measure.sum_apply _ hm]
  exact tsum_congr fun i => (Measure.map_apply (mark_meas S Z mZ i) hm).symm

include mF in
private theorem slice (t : ℝ) (v : A × ℝ) {D : Set E} (hD : MeasurableSet D) :
    volume ((fun a : ℝ => (a,v)) ⁻¹' covering F t D)=
      ∫⁻ u in Ioc 0 v.2,D.indicator (fun _ => (1:ℝ≥0∞)) (F (v.1,u)) := by
  let C:=Ico 0 v.2 ∩ ((fun u : ℝ => F (v.1,u)) ⁻¹' D)
  have mf : Measurable (fun u : ℝ => F (v.1,u)) := mF.comp (measurable_const.prodMk measurable_id)
  have mc : MeasurableSet C := measurableSet_Ico.inter (mf hD)
  change volume ((fun a : ℝ => t-a) ⁻¹' C)=_
  rw [(volume.measurePreserving_sub_left t).measure_preimage mc.nullMeasurableSet,←restrict_Ico_eq_restrict_Ioc]
  change volume C=∫⁻ u in Ico 0 v.2,(((fun u : ℝ => F (v.1,u)) ⁻¹' D).indicator (fun _ => (1:ℝ≥0∞))) u
  calc
    _ = (volume.restrict (Ico 0 v.2)) ((fun u : ℝ => F (v.1,u)) ⁻¹' D) := by rw [Measure.restrict_apply (mf hD),inter_comm]
    _ = _ := (lintegral_indicator_one (mf hD)).symm

include mZ mF in
theorem calendar_law (P : Measure Ω) [IsLocallyFiniteMeasure (events S Z P).fst]
    (stat : Stationary (events S Z P)) (L : Measure A) [IsProbabilityMeasure L] {r : ℝ}
    (hr : 0<r) (independent_gap : markIntensity (events S Z P)=ENNReal.ofReal r • L.prod (expMeasure r)) (t : ℝ) :
    HasLaw (atTime S Z F t) ((L.prod (expMeasure r)).map F) P := by
  let := isProbabilityMeasure_expMeasure hr
  have m:=atTime_meas S Z mZ F mF t
  refine ⟨m.aemeasurable,?_⟩; ext D hD
  rw [count_covering S Z mZ F mF P t hD,factor _ stat,independent_gap,Measure.prod_apply_symm (covering_meas F mF t hD),
    lintegral_smul_measure,smul_eq_mul]
  have sec (v : A × ℝ) := slice F mF t v hD
  have meas : Measurable (fun v : A × ℝ => volume ((fun a : ℝ => (a,v)) ⁻¹' covering F t D)) :=
    measurable_measure_prodMk_right (covering_meas F mF t hD)
  rw [lintegral_prod _ meas.aemeasurable,Measure.map_apply mF hD,Measure.prod_apply (mF hD)]
  simp only [sec]
  have am : Measurable (fun v : A => ∫⁻ a : ℝ,volume ((fun u : ℝ => (u,(v,a))) ⁻¹' covering F t D) ∂expMeasure r) :=
    meas.lintegral_prod_right'
  simp only [sec] at am
  rw [←lintegral_const_mul _ am]
  apply lintegral_congr; intro v
  exact (PoissonDrain.observation hr (fun u : ℝ => F (v,u)) (mF.comp (measurable_const.prodMk measurable_id)) D hD).symm

end LeanQueueingTheory.Queue.PoissonSampling

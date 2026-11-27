import LeanQueueingTheory.Queue.PoissonSampling
import LeanQueueingTheory.Queue.PriorityConservation

/-! # Successor epochs preserve the typical state law

Reindexing the entire two-sided sequence identifies the incoming and outgoing
marks. Translation of each marked point by its own gap preserves intensity.
These two facts turn the sample-wise workload recursion into a fixed-law
identity, and identify the ordinary-time and arrival-time workloads.
-/
namespace LeanQueueingTheory.Queue.PoissonSampling
open MeasureTheory ProbabilityTheory Set ContinuousTime.StationaryLittle ContinuousTime.StationaryRecurrence
open scoped ENNReal NNReal
variable {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
  (S : Stream Ω) (Z : ℤ → Ω → A) (mZ : ∀ i,Measurable (Z i))
  (P : Measure Ω) [IsLocallyFiniteMeasure (events S Z P).fst] (stat : Stationary (events S Z P))

private def sample (delay : A × ℝ → ℝ) (D : Set (A × ℝ)) : Set (Mark A) :=
  {z | z.1+delay z.2∈unitWindow ∧ z.2∈D}

private theorem sample_meas {delay : A × ℝ → ℝ} (md : Measurable delay) {D : Set (A × ℝ)} (hD : MeasurableSet D) :
    MeasurableSet (sample delay D) :=
  ((measurable_fst.add (md.comp measurable_snd)) measurableSet_Ioc).inter (measurable_snd hD)

include stat in
private theorem intensity_sample [IsFiniteMeasure (markIntensity (events S Z P))]
    {delay : A × ℝ → ℝ} (md : Measurable delay) {D : Set (A × ℝ)} (hD : MeasurableSet D) :
    events S Z P (sample delay D)=markIntensity (events S Z P) D := by
  let ν:=markIntensity (events S Z P)
  have eq:=congrArg (fun M : Measure (Mark A) => M (sample delay D)) (factor _ stat)
  apply eq.trans
  rw [Measure.prod_apply_symm (sample_meas md hD)]
  have slice (y : A × ℝ) : volume ((fun a : ℝ => (a,y)) ⁻¹' sample delay D)=D.indicator (fun _ => (1:ℝ≥0∞)) y := by
    by_cases hy : y∈D
    · have seteq : (fun a : ℝ => (a,y)) ⁻¹' sample delay D=Ioc (0-delay y) (1-delay y) := by
        ext a; change ((0<a+delay y ∧ a+delay y≤1) ∧ y∈D) ↔ _; simp only [hy,and_true,mem_Ioc]; constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
      rw [seteq,indicator_of_mem hy,Real.volume_Ioc]; simp
    · have seteq : (fun a : ℝ => (a,y)) ⁻¹' sample delay D=∅ := by ext a; simp [sample,hy]
      simp [seteq,hy]
  simp_rw [slice]; exact lintegral_indicator_one hD

include mZ stat in
theorem successor (F : A × ℝ → E) (mF : Measurable F) (pre : A → E) (mp : Measurable pre)
    (L : Measure A) [IsProbabilityMeasure L] {r : ℝ} (hr : 0<r)
    (independent_gap : markIntensity (events S Z P)=ENNReal.ofReal r • L.prod (expMeasure r))
    (dynamics : ∀ i,∀ᵐ w ∂P,F (Z i w,S.time (i+1) w-S.time i w)=pre (Z (i+1) w)) :
    (L.prod (expMeasure r)).map F=L.map pre := by
  let := isProbabilityMeasure_expMeasure hr
  let J:=L.prod (expMeasure r)
  let M:=events S Z P
  let ν:=markIntensity M
  let : IsFiniteMeasure (markIntensity (events S Z P)) := ⟨by rw [independent_gap,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]; exact ENNReal.ofReal_lt_top⟩
  ext D hD
  let A₁:=sample Prod.snd (F ⁻¹' D)
  let A₀:=sample (fun _ : A × ℝ => (0:ℝ)) ((pre ∘ Prod.fst) ⁻¹' D)
  have m1 := sample_meas measurable_snd (mF hD)
  have m0 := sample_meas (delay := fun _ => (0:ℝ)) measurable_const ((mp.comp measurable_fst) hD)
  have sample_eq (i : ℤ) : P.map (mark S Z i) A₁=P.map (mark S Z (i+1)) A₀ := by
    rw [Measure.map_apply (mark_meas S Z mZ i) m1,Measure.map_apply (mark_meas S Z mZ _) m0]
    apply measure_congr
    filter_upwards [dynamics i] with w hw
    change (_+(_-_)∈unitWindow ∧ F (Z i w,S.time (i+1) w-S.time i w)∈D) = (_+0∈unitWindow ∧ pre (Z (i+1) w)∈D)
    simp [hw,mark]
  have equality : M A₁=M A₀ := by
    change Measure.sum _ A₁=Measure.sum _ A₀
    rw [Measure.sum_apply _ m1,Measure.sum_apply _ m0]
    exact (tsum_congr sample_eq).trans ((Equiv.addRight (1:ℤ)).tsum_eq (fun i => P.map (mark S Z i) A₀))
  have out := intensity_sample S Z P stat measurable_snd (mF hD)
  have inc := intensity_sample S Z P stat (delay := fun _ => 0) measurable_const ((mp.comp measurable_fst) hD)
  change M A₁=ν (F ⁻¹' D) at out
  change M A₀=ν ((pre ∘ Prod.fst) ⁻¹' D) at inc
  have eq:=out.symm.trans (equality.trans inc)
  change markIntensity (events S Z P) _=markIntensity (events S Z P) _ at eq
  rw [independent_gap,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul] at eq
  have raw:=ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top |>.mp eq
  rw [Measure.map_apply mF hD,Measure.map_apply mp hD]
  have proj : MeasurePreserving Prod.fst (L.prod (expMeasure r)) L := measurePreserving_fst
  exact raw.trans (proj.measure_preimage (mp hD).nullMeasurableSet)

end LeanQueueingTheory.Queue.PoissonSampling

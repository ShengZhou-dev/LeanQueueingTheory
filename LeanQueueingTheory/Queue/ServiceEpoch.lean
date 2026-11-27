import LeanQueueingTheory.ContinuousTime.PoissonFromGaps
import LeanQueueingTheory.Queue.FiniteServiceCycle

/-! # Actual M/G/1 departures on a Poisson arrival path, with a fresh residual stream -/
namespace LeanQueueingTheory.Queue.ServiceEpoch
open MeasureTheory ProbabilityTheory Set ContinuousTime Probability.Exponential Probability.IidSequence
open PoissonArrival Probability.Randomization
open scoped NNReal ENNReal

variable (r : ℝ≥0)

structure Stream where
  epochs : Gaps → Epochs
  measurable : ∀ n,Measurable (fun w => (epochs w).time n)
  times : ∀ᵐ w ∂gapLaw r,∀ n,(epochs w).time n=prefixTime (n+1) w
  poisson : IsPoissonProcess (fun t w => (epochs w).count t) r (gapLaw r)

theorem exists_stream (pos : 0<r) : Nonempty (Stream r) := by
  obtain ⟨e,hm,he,hN⟩:=canonical_process r pos
  exact ⟨⟨e,hm,he,hN⟩⟩

variable {r} (S : Stream r) (hr : 0<r)

def ready (n : ℕ) : Gaps → Gaps := if n=0 then suffix 1 else id
def idle (n : ℕ) (w : Gaps) := if n=0 then w 0 else 0

private theorem ready_meas (n : ℕ) : Measurable (ready n) := by
  by_cases h : n=0 <;> simp [ready,h,measurable_suffix,measurable_id]

include hr in
theorem ready_law (n : ℕ) : HasLaw (ready n) (gapLaw r) (gapLaw r) := by
  let := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  by_cases h : n=0
  · simpa [ready,h,gapLaw] using suffix_law (expMeasure (r:ℝ)) 1
  · exact ⟨ready_meas n |>.aemeasurable,by simp [ready,h]⟩

namespace Stream
noncomputable def count (n : ℕ) (p : ℝ≥0 × Gaps) := (S.epochs (ready n p.2)).count p.1
noncomputable def future (n : ℕ) (p : ℝ≥0 × Gaps) := restart S.epochs p.1 (ready n p.2)
noncomputable def epoch (n : ℕ) (p : ℝ≥0 × Gaps) := idle n p.2+(p.1:ℝ)
noncomputable def after (n : ℕ) (p : ℝ≥0 × Gaps) := n+(S.epochs p.2).count (epoch n p)-1

theorem count_meas (n : ℕ) : Measurable (S.count n) := Epochs.measurable_count
  (fun j => (S.measurable j).comp ((ready_meas n).comp measurable_snd)) (NNReal.continuous_coe.measurable.comp measurable_fst)

theorem future_meas (n : ℕ) : Measurable (S.future n) := by
  let T (p : ℝ≥0 × Gaps) := (p.1:ℝ)
  let W (p : ℝ≥0 × Gaps) := ready n p.2
  have hm : Measurable W := (ready_meas n).comp measurable_snd
  have ht : Measurable T := NNReal.continuous_coe.measurable.comp measurable_fst
  have combine : Measurable (fun v : ℕ × (ℝ≥0 × Gaps) =>
      excess (T v.2-prefixTime v.1 (W v.2)) (suffix v.1 (W v.2))) := by
    apply measurable_from_prod_countable_right; intro j
    exact measurable_excess.comp ((ht.sub ((measurable_prefixTime j).comp hm)).prodMk ((measurable_suffix j).comp hm))
  exact combine.comp ((S.count_meas n).prodMk measurable_id)

include hr in
theorem idle_shift : ∀ᵐ w ∂gapLaw r,∀ t : ℝ≥0,
    (S.epochs w).count (w 0+t)=1+(S.epochs (suffix 1 w)).count t := by
  let := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  have tail := suffix_law (expMeasure (r:ℝ)) 1
  have transfer := Measure.tendsto_ae_map tail.aemeasurable
  rw [tail.map_eq] at transfer
  filter_upwards [S.times,transfer.eventually S.times] with w hw hw' t
  have shift (j : ℕ) : (S.epochs w).time (j+1)=w 0+(S.epochs (suffix 1 w)).time j := by
    rw [hw,hw',prefixTime,prefixTime,Finset.sum_range_succ']; simp [suffix,add_comm]
  have first : (S.epochs w).time 0=w 0 := by simp [hw,prefixTime]
  have le (j : ℕ) : (S.epochs w).count (w 0+t)≤j ↔ 1+(S.epochs (suffix 1 w)).count t≤j := by
    cases j with
    | zero => rw [Epochs.count_le,first]; have h:=t.coe_nonneg; constructor <;> intro e <;> linarith
    | succ j =>
      rw [Epochs.count_le,shift,show (1+(S.epochs (suffix 1 w)).count t≤j+1) ↔ (S.epochs (suffix 1 w)).count t≤j by omega,
        Epochs.count_le]; exact add_lt_add_iff_left _
  exact le_antisymm ((le _).mpr le_rfl) ((le _).mp le_rfl)

include hr in
theorem departure_recursion (n : ℕ) : ∀ᵐ w ∂gapLaw r,∀ b : ℝ≥0,S.after n (b,w)=n-1+S.count n (b,w) := by
  filter_upwards [idle_shift S hr] with w hw b
  by_cases h : n=0
  · subst n; simp [after,epoch,idle,count,ready,hw]
  · simp [after,epoch,idle,count,ready,h]; omega

include hr in
theorem service_restart (B : Measure ℝ≥0) [IsProbabilityMeasure B] (n : ℕ) :
    HasLaw (fun p => (S.count n p,S.future n p)) ((arrivals r ∘ₘ B).prod (gapLaw r)) (B.prod (gapLaw r)) := by
  let := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  let : IsProbabilityMeasure (gapLaw (r:ℝ)) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let X := fun p => (S.count n p,S.future n p)
  have meas : Measurable X := (S.count_meas n).prodMk (S.future_meas n)
  refine ⟨meas.aemeasurable,Measure.ext_prod (fun {A D} hA hD => ?_)⟩
  change (B.prod (gapLaw (r:ℝ))).map X (A ×ˢ D)=_
  rw [Measure.map_apply meas (hA.prod hD),Measure.prod_apply (meas (hA.prod hD)),Measure.prod_prod]
  have slice (t : ℝ≥0) : gapLaw r (Prod.mk t ⁻¹' (X ⁻¹' (A ×ˢ D)))=(arrivals r t A)*gapLaw r D := by
    have fresh:=restart_law_indep (NNReal.coe_pos.mpr hr) S.epochs S.measurable S.times t.coe_nonneg
    have both:=fresh.2.hasLaw_prod (S.poisson.count_law t) fresh.1
    have law:=both.comp (ready_law hr n)
    exact (law.measure_eq (p := fun u => u∈A ×ˢ D) (hA.prod hD)).trans (Measure.prod_prod _ _)
  simp_rw [slice]; rw [lintegral_mul_const _ ((arrivals r).measurable_coe hA),←Measure.bind_apply hA (arrivals r).aemeasurable]

end Stream
end LeanQueueingTheory.Queue.ServiceEpoch

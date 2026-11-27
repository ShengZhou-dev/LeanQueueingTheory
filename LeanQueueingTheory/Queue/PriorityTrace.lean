import LeanQueueingTheory.Queue.PriorityCountdown

/-! # Finite-horizon work conservation for a tagged wait -/
namespace LeanQueueingTheory.Queue.Priority.Countdown
open MeasureTheory ProbabilityTheory Set ThresholdPolicy
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The remaining eligible work is known before the next independent Poisson
gap and its service mark. Once it empties, subsequent marks have no effect. -/
structure Trace (P : Measure Ω) (B : Measure ℝ≥0) (r : ℝ) where
  left : ℕ → Ω → ℝ≥0
  gap : ℕ → Ω → ℝ≥0
  job : ℕ → Ω → ℝ≥0
  ml : ∀ n,Measurable (left n)
  mg : ∀ n,Measurable (gap n)
  mj : ∀ n,Measurable (job n)
  fresh : ∀ n,HasLaw (fun w => (left n w,(gap n w,job n w)))
    ((P.map (left n)).prod ((exponentialGap r).prod B)) P
  update : ∀ n,∀ᵐ w ∂P,left (n+1) w=next (left n w) (gap n w) (job n w)

namespace Trace
variable {P : Measure Ω} {B : Measure ℝ≥0} {r : ℝ} (T : Trace P B r)

noncomputable def spent (n : ℕ) (w : Ω) : ℝ≥0∞ := ((min (T.left n w) (T.gap n w):ℝ≥0):ℝ≥0∞)
noncomputable def added (n : ℕ) (w : Ω) : ℝ≥0∞ := (overtaking (T.left n w) (T.gap n w) (T.job n w):ℝ≥0∞)
noncomputable def elapsed (w : Ω) := ∑' n,T.spent n w
theorem spent_meas (n : ℕ) : Measurable (T.spent n) := ((T.ml n).min (T.mg n)).coe_nnreal_ennreal
theorem added_meas (n : ℕ) : Measurable (T.added n) :=
  (Measurable.ite (measurableSet_lt (T.mg n) (T.ml n)) (T.mj n) measurable_const).coe_nnreal_ennreal
theorem elapsed_meas : Measurable T.elapsed := Measurable.tsum T.spent_meas

theorem truncated : ∀ᵐ w ∂P,∀ n : ℕ,(T.left n w:ℝ≥0∞)+(∑ k ∈ Finset.range n,T.spent k w)=
    (T.left 0 w:ℝ≥0∞)+∑ k ∈ Finset.range n,T.added k w := by
  filter_upwards [ae_all_iff.mpr T.update] with w hw n
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (T.left (n+1) w:ℝ≥0∞)+T.spent n w=(T.left n w:ℝ≥0∞)+T.added n w := by
      rw [hw n]; unfold spent added; exact_mod_cast step (T.left n w) (T.gap n w) (T.job n w)
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    calc
      _ = ((T.left (n+1) w:ℝ≥0∞)+T.spent n w)+∑ k ∈ Finset.range n,T.spent k w := by ac_rfl
      _ = ((T.left n w:ℝ≥0∞)+∑ k ∈ Finset.range n,T.spent k w)+T.added n w := by rw [e]; ac_rfl
      _ = _ := by rw [ih]; ac_rfl

variable [IsProbabilityMeasure B] (hr : 0<r)
include hr in
theorem compensation (n : ℕ) : (∫⁻ w,T.added n w ∂P)=(ENNReal.ofReal r*massMean B)*(∫⁻ w,T.spent n w ∂P) := by
  let := isProbabilityMeasure_expMeasure hr
  let : IsProbabilityMeasure (exponentialGap r) := Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable Real.toNNReal (expMeasure r))
  let J:=(exponentialGap r).prod B; let H:=P.map (T.left n)
  let f (z : ℝ≥0 × (ℝ≥0 × ℝ≥0)) := (overtaking z.1 z.2.1 z.2.2:ℝ≥0∞)
  let g (z : ℝ≥0 × (ℝ≥0 × ℝ≥0)) := ((min z.1 z.2.1:ℝ≥0):ℝ≥0∞)
  have mf : Measurable f := (Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst)
    (measurable_snd.comp measurable_snd) measurable_const).coe_nnreal_ennreal
  have mg : Measurable g := by unfold g; fun_prop
  have ef : (∫⁻ w,T.added n w ∂P)=∫⁻ z,f z ∂H.prod J := (T.fresh n).lintegral_comp mf.aemeasurable
  have eg : (∫⁻ w,T.spent n w ∂P)=∫⁻ z,g z ∂H.prod J := (T.fresh n).lintegral_comp mg.aemeasurable
  rw [ef,eg,lintegral_prod _ mf.aemeasurable,lintegral_prod _ mg.aemeasurable,←lintegral_const_mul _ mg.lintegral_prod_right']
  exact lintegral_congr fun v => reward hr B v

noncomputable def work (n : ℕ) := ∫⁻ w,(T.left n w:ℝ≥0∞) ∂P
noncomputable def time (n : ℕ) := ∫⁻ w,T.spent n w ∂P

include hr in
theorem budget (n : ℕ) : T.work n+(∑ k ∈ Finset.range n,T.time k)=
    T.work 0+(ENNReal.ofReal r*massMean B)*(∑ k ∈ Finset.range n,T.time k) := by
  have e:=lintegral_congr_ae (T.truncated.mono fun _ h => h n)
  simpa only [work,time,lintegral_add_left (T.ml _).coe_nnreal_ennreal,lintegral_finsetSum _ (fun i _ => T.spent_meas i),
    lintegral_finsetSum _ (fun i _ => T.added_meas i),T.compensation hr,Finset.mul_sum] using e

end Trace
end LeanQueueingTheory.Queue.Priority.Countdown

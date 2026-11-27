import LeanQueueingTheory.Queue.BusyHittingMoments
import LeanQueueingTheory.Queue.MM1Relaxation

/-! # Calendar time up to the proposal that empties an M/M/1 queue -/
namespace LeanQueueingTheory.MM1.Busy
open MeasureTheory ProbabilityTheory Set ContinuousTime ContinuousTime.PoissonArrival
open Probability Probability.Exponential
open scoped NNReal

theorem measurable_hit (i : ℕ) : Measurable (hit i) := by
  classical
  apply measurable_of_Iic
  intro k
  have he : hit i ⁻¹' Iic k =
      {w | ¬∃ j, lengthAt j i w=0} ∪ {w | ∃ j, j≤k ∧ lengthAt j i w=0} := by
    ext w
    by_cases h : ∃ j, lengthAt j i w=0
    · simp [hit,h,Nat.find_le_iff]
    · simp [hit,not_exists.mp h]
  have m (j) : MeasurableSet {w | lengthAt j i w=0} :=
    (Markov.MarkedChain.measurable_after step j i) (measurableSet_singleton _)
  rw [he]
  exact (MeasurableSet.iUnion m).compl.union (MeasurableSet.iUnion fun j =>
    (MeasurableSet.const (j≤k)).inter (m j)) |>.congr (by ext w; simp)

noncomputable abbrev clockLaw (r : Rates) := gapLaw (r.speed:ℝ)

instance (r : Rates) : IsProbabilityMeasure (clockLaw r) := by
  let := isProbabilityMeasure_expMeasure (show 0 < (r.speed:ℝ) from r.speed_pos)
  exact inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

private theorem coordinate (r : Rates) (j : ℕ) :
    HasLaw (fun w : Gaps => w j) (expMeasure r.speed) (clockLaw r) := by
  let := isProbabilityMeasure_expMeasure (show 0 < (r.speed:ℝ) from r.speed_pos)
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure (r.speed:ℝ)) j).hasLaw

private theorem coord_lp (r : Rates) (j : ℕ) : MemLp (fun w : Gaps => w j) 2 (clockLaw r) :=
  (memLp_two_iff_integrable_sq (coordinate r j).aemeasurable.aestronglyMeasurable).mpr
    ((coordinate r j).measurePreserving (measurable_pi_apply j) |>.integrable_comp_of_integrable
      (Exponential.integrable_power (show 0 < (r.speed:ℝ) from r.speed_pos) 2))

theorem clock_lp (r : Rates) (k : ℕ) : MemLp (prefixTime k) 2 (clockLaw r) :=
  memLp_finsetSum (Finset.range k) (fun j _ => coord_lp r j)

theorem clock_mean (r : Rates) (k : ℕ) : ∫ w, prefixTime k w ∂clockLaw r = k/(r.speed:ℝ) := by
  unfold prefixTime
  rw [integral_finsetSum _ (fun j _ => (coord_lp r j).integrable (by norm_num))]
  simp only [(coordinate r _).integral_eq,Exponential.mean (show 0 < (r.speed:ℝ) from r.speed_pos),
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one_div]

theorem clock_second (r : Rates) (k : ℕ) :
    ∫ w, (prefixTime k w)^2 ∂clockLaw r = ((k:ℝ)^2+k)/(r.speed:ℝ)^2 := by
  let := isProbabilityMeasure_expMeasure (show 0 < (r.speed:ℝ) from r.speed_pos)
  have hi : iIndepFun (fun j (w : Gaps) => w j) (clockLaw r) := iIndepFun_infinitePi (fun _ => measurable_id)
  have h := IndepFun.variance_sum (s := Finset.range k) (fun j _ => coord_lp r j) (fun i _ j _ e => hi.indepFun e)
  have hj (j) : variance (fun w : Gaps => w j) (clockLaw r) = 1/(r.speed:ℝ)^2 :=
    ((coordinate r j).identDistrib HasLaw.id).variance_eq.trans (Exponential.variance_eq (show 0 < (r.speed:ℝ) from r.speed_pos))
  simp only [hj,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one_div] at h
  change variance (∑ j ∈ Finset.range k, (fun w : Gaps => w j)) (clockLaw r) = _ at h
  rw [show (∑ j ∈ Finset.range k, (fun w : Gaps => w j))=prefixTime k from funext (fun w => by simp [prefixTime]),
    variance_eq_sub (clock_lp r k),clock_mean] at h
  change (∫ w, (prefixTime k w)^2 ∂clockLaw r)-(k/(r.speed:ℝ))^2=_ at h
  rw [←sub_add_cancel (∫ w, (prefixTime k w)^2 ∂clockLaw r) ((k/(r.speed:ℝ))^2),h]
  ring

noncomputable def duration (i : ℕ) (z : Gaps × Innovation) := prefixTime (hit i z.2) z.1

theorem measurable_duration (i : ℕ) : Measurable (duration i) := by
  have h : Measurable (fun z : ℕ × Gaps => prefixTime z.1 z.2) :=
    measurable_from_prod_countable_right measurable_prefixTime
  exact h.comp (((measurable_hit i).comp measurable_snd).prodMk measurable_fst)

theorem first_empty (i : ℕ) (e : Gaps → Epochs) (g : Gaps) (w : Innovation)
    (positive : 0 < (e g).time 0) (epochs : ∀ k, (e g).time k=prefixTime (k+1) g)
    (empty : ∃ n, lengthAt n i w=0) :
    lengthAt ((e g).count (duration i (g,w))) i w=0 ∧
    ∀ t : ℝ, 0 ≤ t → t < duration i (g,w) → 0 < lengthAt ((e g).count t) i w := by
  have b (k) : (e g).boundary k=prefixTime k g := by cases k <;> simp [Epochs.boundary,prefixTime,epochs]
  have eq : duration i (g,w) = (e g).boundary (hit i w) := (b _).symm
  have inc := (e g).boundary_strict positive
  rw [eq,(e g).count_on_cycle (n := hit i w) ⟨le_rfl,inc (Nat.lt_succ_self _)⟩]
  refine ⟨(hit_spec i empty).1,fun t ht h => (hit_spec i empty).2 _ ?_⟩
  apply inc.lt_iff_lt.mp
  exact ((e g).count_bounds ht).1.trans_lt h

end LeanQueueingTheory.MM1.Busy

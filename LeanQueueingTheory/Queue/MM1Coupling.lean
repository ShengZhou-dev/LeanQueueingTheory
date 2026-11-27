import LeanQueueingTheory.Queue.MM1Process
import Mathlib.Probability.StrongLaw

/-! # Coalescence of stable M/M/1 queues

All initial queue lengths see the same births and potential completions.
Their order is preserved. The strictly negative mean net input forces every
finite initial queue to empty eventually, after which the coupled paths agree.
-/
namespace LeanQueueingTheory.MM1
open MeasureTheory ProbabilityTheory Set Filter
open LeanQueueingTheory.Markov LeanQueueingTheory.ContinuousTime
open scoped Topology

abbrev Innovation := ℕ → Bool
noncomputable abbrev inputs (r : Rates) := Measure.infinitePi (fun _ : ℕ => marks r)

def lengthAt (n i : ℕ) (w : Innovation) := MarkedChain.after step n i w

private theorem update (n i : ℕ) (w : Innovation) : lengthAt (n+1) i w = step (lengthAt n i w) (w n) :=
  MarkedChain.after_succ_last step n i w

private theorem step_mono (b : Bool) : Monotone (fun i => step i b) := by
  intro i j hij
  cases b <;> simp [step] <;> omega

theorem length_mono (n : ℕ) (w : Innovation) : Monotone (fun i => lengthAt n i w) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih =>
    intro i j hij
    change lengthAt (n+1) i w ≤ lengthAt (n+1) j w
    rw [update,update]
    exact step_mono (w n) (ih hij)

theorem length_distance (n i j : ℕ) (w : Innovation) :
    |(lengthAt n i w : ℝ) - (lengthAt n j w : ℝ)| ≤ |(i:ℝ)-j| := by
  have step_dist (k l : ℕ) (b : Bool) : |(step k b : ℝ)-(step l b : ℝ)| ≤ |(k:ℝ)-l| := by
    cases b
    · cases k <;> cases l <;> simp [step,abs_of_nonneg,abs_of_nonpos] <;> grind [abs_nonneg,le_abs_self,neg_le_abs]
    · simp [step]
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [update,update]; exact (step_dist _ _ _).trans ih

private def drift (b : Bool) : ℝ := if b then 1 else -1

private theorem negative_drift (r : Rates) : ∫ b, drift b ∂marks r < 0 := by
  rw [marks,integral_bernoulliMeasure]
  simp [drift]
  have h : (r.speed : ℝ) * (r.birthChance : ℝ) < r.speed * (1-(r.birthChance : ℝ)) := by
    rw [r.scaled_birth,r.scaled_death]
    exact r.stable
  linarith only [lt_of_mul_lt_mul_left h r.speed.coe_nonneg]

private theorem net_input (r : Rates) : ∀ᵐ w ∂inputs r,
    Tendsto (fun n => ∑ k ∈ Finset.range n, drift (w k)) atTop atBot := by
  let X := fun k (w : Innovation) => drift (w k)
  have hm : Measurable drift := .of_discrete
  have law (k : ℕ) : HasLaw (fun w : Innovation => w k) (marks r) (inputs r) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => marks r) k).hasLaw
  have hd : HasLaw drift ((marks r).map drift) (marks r) := ⟨hm.aemeasurable,rfl⟩
  have hl (k : ℕ) : HasLaw (X k) ((marks r).map drift) (inputs r) := hd.comp (law k)
  have int : Integrable (X 0) (inputs r) := (law 0).measurePreserving (measurable_pi_apply 0) |>.integrable_comp_of_integrable
    (integrable_bernoulliMeasure true false r.birthChance drift)
  have ind : iIndepFun X (inputs r) := iIndepFun_infinitePi (fun _ => hm)
  have h := strong_law_ae_real X int (fun _ _ hij => ind.indepFun hij) (fun k => (hl k).identDistrib (hl 0))
  have hmean : ∫ w, X 0 w ∂inputs r = ∫ b, drift b ∂marks r := (law 0).integral_comp hm.aestronglyMeasurable
  rw [hmean] at h
  filter_upwards [h] with w hw
  apply (tendsto_natCast_atTop_atTop.atTop_mul_neg (negative_drift r) hw).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')

private theorem hits_zero (w : Innovation)
    (hnet : Tendsto (fun n => ∑ k ∈ Finset.range n, drift (w k)) atTop atBot) (i : ℕ) :
    ∃ n, lengthAt n i w = 0 := by
  by_contra! hn
  have eq (n : ℕ) : (lengthAt n i w : ℝ) = i + ∑ k ∈ Finset.range n, drift (w k) := by
    induction n with
    | zero => simp [lengthAt,MarkedChain.after]
    | succ n ih =>
      rw [update,Finset.sum_range_succ,← add_assoc,← ih]
      have hpos : 1 ≤ lengthAt n i w := Nat.one_le_iff_ne_zero.mpr (hn n)
      cases h : w n <;> simp [step,drift,Nat.cast_sub hpos,sub_eq_add_neg]
  obtain ⟨n,hz⟩ := (hnet.eventually (eventually_lt_atBot (-(i:ℝ)))).exists
  have hnon : (0 : ℝ) ≤ lengthAt n i w := Nat.cast_nonneg _
  linarith [eq n]

theorem eventually_empty (r : Rates) (i : ℕ) : ∀ᵐ w ∂inputs r, ∃ n, lengthAt n i w = 0 := by
  filter_upwards [net_input r] with w hw
  exact hits_zero w hw i

/-- For almost every common sequence of proposals, all pairs of finite initial
levels eventually agree forever. The coupling time may depend on the pair. -/
theorem coalescence (r : Rates) : ∀ᵐ w ∂inputs r, ∀ i j : ℕ,
    ∀ᶠ n in atTop, lengthAt n i w = lengthAt n j w := by
  filter_upwards [net_input r] with w hw i j
  obtain ⟨m,hm⟩ := hits_zero w hw (max i j)
  have hi := length_mono m w (le_max_left i j)
  have hj := length_mono m w (le_max_right i j)
  change lengthAt m i w ≤ lengthAt m (max i j) w at hi
  change lengthAt m j w ≤ lengthAt m (max i j) w at hj
  rw [hm] at hi hj
  apply eventually_atTop.mpr
  refine ⟨m,fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ n _ ih => rw [update,update,ih]

end LeanQueueingTheory.MM1

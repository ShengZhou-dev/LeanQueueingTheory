import LeanQueueingTheory.Queue.MM1Coupling
import Mathlib.Probability.Moments.Variance

/-! # Number of M/M/1 proposals up to the first empty queue -/
namespace LeanQueueingTheory.MM1.Busy
open MeasureTheory ProbabilityTheory Filter Set Markov Probability.IidSequence
open scoped Topology

/-- Truncate the first hitting index at the available number of proposals. -/
def cut : ℕ → ℕ → Innovation → ℕ
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | n+1, i+1, w => 1+cut n (step (i+1) (w 0)) (suffix 1 w)

theorem cut_le (n i : ℕ) (w : Innovation) : cut n i w ≤ n := by
  induction n generalizing i w with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact Nat.add_le_add_left (ih ..) 1 |>.trans_eq (Nat.add_comm ..)

theorem cut_le_iff (n i k : ℕ) (w : Innovation) :
    cut n i w ≤ k ↔ n ≤ k ∨ ∃ j ≤ k, lengthAt j i w = 0 := by
  induction n generalizing i k w with
  | zero => simp [cut]
  | succ n ih =>
    cases i with
    | zero => exact iff_of_true (Nat.zero_le _) (.inr ⟨0,Nat.zero_le _,rfl⟩)
    | succ i =>
      cases k with
      | zero => simp [cut,lengthAt,MarkedChain.after]
      | succ k =>
        rw [cut,Nat.add_comm 1,Nat.succ_le_succ_iff,ih,Nat.succ_le_succ_iff]
        apply or_congr_right
        constructor
        · rintro ⟨j,hj,h⟩; exact ⟨j+1,Nat.succ_le_succ hj,h⟩
        · rintro ⟨j,hj,h⟩
          cases j with
          | zero => contradiction
          | succ j => exact ⟨j,Nat.le_of_succ_le_succ hj,h⟩

theorem measurable_cut (n i : ℕ) : Measurable (cut n i) := by
  induction n generalizing i with
  | zero => exact measurable_const
  | succ n ih =>
    cases i with
    | zero => exact measurable_const
    | succ i =>
      have hm : Measurable (fun z : Bool × Innovation => cut n (step (i+1) z.1) z.2) :=
        measurable_from_prod_countable_right (fun b => ih (step (i+1) b))
      exact measurable_const.add (hm.comp ((measurable_pi_apply 0).prodMk (measurable_suffix 1)))

noncomputable def hit (i : ℕ) (w : Innovation) : ℕ := by
  classical
  exact if h : ∃ j, lengthAt j i w = 0 then Nat.find h else 0

theorem hit_spec (i : ℕ) {w : Innovation} (h : ∃ j, lengthAt j i w = 0) :
    lengthAt (hit i w) i w = 0 ∧ ∀ j < hit i w, 0 < lengthAt j i w := by
  classical
  rw [hit,dif_pos h]
  exact ⟨Nat.find_spec h,fun _ hj => Nat.pos_of_ne_zero (Nat.find_min h hj)⟩

theorem cut_eq_min (n i : ℕ) {w : Innovation} (h : ∃ j, lengthAt j i w=0) :
    cut n i w = min n (hit i w) := by
  have ⟨hz,hpos⟩ := hit_spec i h
  apply le_antisymm
  · exact le_min (cut_le ..) ((cut_le_iff ..).mpr (.inr ⟨_,le_rfl,hz⟩))
  · rcases (cut_le_iff n i _ w).mp le_rfl with hl|⟨j,hj,h0⟩
    · exact (min_le_left ..).trans hl
    · exact (min_le_right ..).trans ((le_of_not_gt (fun e => (hpos j e).ne' h0)).trans hj)

theorem integrable_cut (r : Rates) (n i k : ℕ) :
    Integrable (fun w => (cut n i w:ℝ)^k) (inputs r) := by
  refine (integrable_const ((n:ℝ)^k)).mono' ((Measurable.of_discrete (f := fun j : ℕ => (j:ℝ)^k)).comp (measurable_cut n i)).aestronglyMeasurable ?_
  exact ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.pow_le_pow_left (cut_le n i w) k

noncomputable def moment (r : Rates) (n i k : ℕ) := ∫ w, (cut n i w:ℝ)^k ∂inputs r

/-- Integrate first over the two possible first marks and then over the
independent remaining marks. -/
theorem backward (r : Rates) (n i : ℕ) (f : ℕ → ℝ) :
    (∫ w, f (cut (n+1) (i+1) w) ∂inputs r) =
      r.birthChance.val * (∫ w, f (1+cut n (i+2) w) ∂inputs r) +
      (1-r.birthChance.val) * (∫ w, f (1+cut n i w) ∂inputs r) := by
  let g := fun (z : Bool × Innovation) => f (1+cut n (step (i+1) z.1) z.2)
  have hm : Measurable g := measurable_from_prod_countable_right (fun b =>
    Measurable.of_discrete.comp (measurable_const.add (measurable_cut n (step (i+1) b))))
  have hi : Integrable g ((marks r).prod (inputs r)) := by
    let c := ∑ j ∈ Finset.range (n+2), ‖f j‖
    apply (integrable_const c).mono' hm.aestronglyMeasurable
    apply ae_of_all
    intro z
    exact Finset.single_le_sum (f := fun j => ‖f j‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr
      (show 1+cut n (step (i+1) z.1) z.2 < n+2 by have h := cut_le n (step (i+1) z.1) z.2; omega))
  have h := (head_tail_law (marks r)).integral_comp (f := g) hm.aestronglyMeasurable
  change (∫ w, g (w 0,suffix 1 w) ∂inputs r) = _
  change (∫ w, g (w 0,suffix 1 w) ∂inputs r) = ∫ z, g z ∂(marks r).prod (inputs r) at h
  rw [h, integral_prod g hi,marks,integral_bernoulliMeasure]
  simp [g,step,smul_eq_mul]

end LeanQueueingTheory.MM1.Busy

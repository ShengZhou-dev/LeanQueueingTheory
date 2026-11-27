import LeanQueueingTheory.NetworkCalculus.Leftover
import Mathlib.Probability.Distributions.Bernoulli

/-! # Two complementary traffic paths for a fixed-interval arrival envelope

Two equiprobable cross flows share two units of rate. Each satisfies the
unit-rate envelope up to a deviation of at most two. On any fixed interval
at most one of them exceeds the envelope at all.
-/
namespace LeanQueueingTheory.NetworkCalculus.IntervalTraffic
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable def high (t : ℝ) : ℝ :=
  if t ≤ 1 then 2*t else if t ≤ 3 then 2 else if t ≤ 4 then 2*(t-2) else t

noncomputable def traffic (w : Bool) (t : ℝ) : ℝ :=
  if w then high t else 2*t-high t

theorem complement (w : Bool) (t : ℝ) : traffic w t+traffic (!w) t = 2*t := by
  cases w <;> simp [traffic]

theorem increment (w : Bool) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ traffic w t-traffic w s ∧ traffic w t-traffic w s ≤ 2*(t-s) := by
  cases w <;> simp only [traffic,Bool.false_eq_true,if_false,if_true,high] <;>
    split_ifs <;> constructor <;> linarith

theorem nonneg (w : Bool) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ traffic w t := by
  have z : traffic w 0 = 0 := by cases w <;> norm_num [traffic,high]
  simpa [z] using (increment w ht).1

theorem deviation (w : Bool) {t : ℝ} (ht : 0 ≤ t) : t-1 ≤ traffic w t ∧ traffic w t ≤ t+1 := by
  cases w <;> simp only [traffic,Bool.false_eq_true,if_false,if_true,high] <;>
    split_ifs <;> constructor <;> linarith

noncomputable def cross (w : Bool) : Curve := fun t => ENNReal.ofReal (traffic w t)
noncomputable def unitRate : Curve := fun t => (t : ℝ≥0∞)
noncomputable def capacity : Curve := fun t => ENNReal.ofReal (2*(t:ℝ))
noncomputable def tailBound : Curve := fun x => if x<2 then ENNReal.ofReal (1/2) else 0
noncomputable def coin := bernoulliMeasure true false (⟨1/2,by norm_num,by norm_num⟩ : unitInterval)
instance : IsProbabilityMeasure coin := inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure ..))

theorem singleton (w : Bool) : coin {w} = ENNReal.ofReal (1/2) := by
  rw [←ofReal_measureReal]
  congr 1
  cases w
  · rw [coin,bernoulliMeasure_real_apply_of_notMem_of_mem _ .of_discrete (by decide) (by simp)]
    norm_num
  · rw [coin,bernoulliMeasure_real_apply_of_mem_of_notMem _ .of_discrete (by simp) (by decide)]

private theorem breach {u v x : ℝ≥0} {w : Bool}
    (h : (x:ℝ≥0∞) < cross w (u+v) - (cross w u+unitRate v)) :
    (x:ℝ)+traffic w u+v < traffic w (u+v) := by
  have e : (x:ℝ≥0∞)+(cross w u+unitRate v) < cross w (u+v) :=
    lt_of_not_ge fun he => (not_le_of_gt h) (tsub_le_iff_right.mpr he)
  have pos : 0 ≤ (x:ℝ)+(traffic w u+v) := by linarith [x.coe_nonneg,v.coe_nonneg,nonneg w u.coe_nonneg]
  rw [add_assoc]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg pos).mp
  rw [ENNReal.ofReal_add x.coe_nonneg (add_nonneg (nonneg w u.coe_nonneg) v.coe_nonneg),ENNReal.ofReal_add (nonneg w u.coe_nonneg) v.coe_nonneg]
  simpa only [cross,unitRate,NNReal.coe_add,ENNReal.ofReal_coe_nnreal] using e

theorem fixed_interval : TAC coin cross unitRate tailBound := by
  intro u v x
  let S := {w | (x:ℝ≥0∞) < cross w (u+v)-(cross w u+unitRate v)}
  change coin S ≤ tailBound x
  by_cases hx : x<2
  · have excl : ¬(true ∈ S ∧ false ∈ S) := by
      rintro ⟨h,k⟩
      have e := breach h
      have e' := breach k
      have c := complement true ((u:ℝ)+v)
      have d := complement true (u:ℝ)
      simp only [Bool.not_true] at c d
      linarith [x.coe_nonneg]
    have sub : ∃ w : Bool, S ⊆ {w} := by
      by_cases h : true ∈ S
      · exact ⟨true,fun b hb => by cases b; exact (excl ⟨h,hb⟩).elim; rfl⟩
      · exact ⟨false,fun b hb => by cases b; rfl; exact (h hb).elim⟩
    obtain ⟨w,hw⟩ := sub
    simpa only [tailBound,if_pos hx,singleton] using measure_mono (μ := coin) hw
  · have he : S=∅ := eq_empty_iff_forall_notMem.mpr (fun w hw => by
      have h := breach (w := w) (u := u) (v := v) (x := x) hw
      have a := (deviation w (add_nonneg u.coe_nonneg v.coe_nonneg)).2
      have b := (deviation w u.coe_nonneg).1
      have ge : (2:ℝ) ≤ x := by exact_mod_cast le_of_not_gt hx
      exact (not_lt_of_ge (show traffic w ((u:ℝ)+v) ≤ (x:ℝ)+traffic w u+v by linarith only [a,b,ge])) h)
    simp [he]

end LeanQueueingTheory.NetworkCalculus.IntervalTraffic

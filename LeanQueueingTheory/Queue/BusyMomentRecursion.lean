import LeanQueueingTheory.Queue.BusyProposals

/-! # Truncated first-passage moments and their polynomial solutions -/
namespace LeanQueueingTheory.MM1.Busy
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

noncomputable abbrev up (r : Rates) : ℝ := r.birthChance.val
noncomputable abbrev down (r : Rates) : ℝ := 1-up r
noncomputable def drift (r : Rates) := down r-up r

theorem drift_pos (r : Rates) : 0 < drift r := by
  have h : (r.speed:ℝ)*up r < (r.speed:ℝ)*down r := by
    rw [up,down,up,r.scaled_birth,r.scaled_death]
    exact r.stable
  exact sub_pos.mpr (lt_of_mul_lt_mul_left h r.speed.coe_nonneg)

noncomputable def average (r : Rates) (f : ℕ → ℝ) (i : ℕ) := up r*f (i+2)+down r*f i

theorem average_mono (r : Rates) {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) (i : ℕ) :
    average r f i ≤ average r g i :=
  add_le_add (mul_le_mul_of_nonneg_left (h _) r.birthChance.2.1)
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr r.birthChance.2.2))

theorem first_recur (r : Rates) (n i : ℕ) :
    moment r (n+1) (i+1) 1 = 1+average r (fun j => moment r n j 1) i := by
  have h := backward r n i (fun j => (j:ℝ))
  have eq (j) : (∫ w, ((1+cut n j w:ℕ):ℝ) ∂inputs r) = 1+moment r n j 1 := by
    simp only [Nat.cast_add,Nat.cast_one]
    rw [integral_add (integrable_const _) (by simpa using integrable_cut r n j 1)]
    simp [moment]
  conv_lhs => unfold moment; simp only [pow_one]
  rw [h,eq,eq]
  unfold average down up
  ring

theorem second_recur (r : Rates) (n i : ℕ) :
    moment r (n+1) (i+1) 2 = 1+2*average r (fun j => moment r n j 1) i +
        average r (fun j => moment r n j 2) i := by
  have h := backward r n i (fun j => (j:ℝ)^2)
  have eq (j) : (∫ w, ((1+cut n j w:ℕ):ℝ)^2 ∂inputs r) =
      1+2*moment r n j 1+moment r n j 2 := by
    have hi : Integrable (fun w => (cut n j w:ℝ)) (inputs r) := by simpa using integrable_cut r n j 1
    simp only [Nat.cast_add,Nat.cast_one,show ∀ x : ℝ, (1+x)^2 = 1+2*x+x^2 by intro; ring]
    have hn : Integrable (fun w => 1+2*(cut n j w:ℝ)) (inputs r) := (integrable_const 1).add (hi.const_mul 2)
    rw [integral_add hn (integrable_cut r n j 2),
      integral_add (integrable_const 1) (hi.const_mul 2),integral_const_mul]
    simp [moment]
  change (∫ w, (cut (n+1) (i+1) w:ℝ)^2 ∂inputs r) = _
  rw [h,eq,eq]
  unfold average down up
  ring

noncomputable def first (r : Rates) (i : ℕ) := (i:ℝ)/drift r
noncomputable def second (r : Rates) (i : ℕ) :=
  (i:ℝ)^2/(drift r)^2 + (i:ℝ)*(4*up r*down r)/(drift r)^3

theorem first_poisson (r : Rates) (i : ℕ) : first r (i+1) = 1+average r (first r) i := by
  have hn := (drift_pos r).ne'
  simp only [first,average,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp [hn]
  unfold drift down
  ring

theorem second_poisson (r : Rates) (i : ℕ) :
    second r (i+1) = 1+2*average r (first r) i+average r (second r) i := by
  have hn := (drift_pos r).ne'
  simp only [first,second,average,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp [hn]
  unfold drift down
  ring

@[simp] theorem cut_zero_level (n : ℕ) (w : Innovation) : cut n 0 w = 0 := by cases n <;> rfl
@[simp] theorem zero_moment (r : Rates) (n k : ℕ) (hk : k ≠ 0) : moment r n 0 k = 0 := by simp [moment,hk]
@[simp] theorem zero_horizon (r : Rates) (i k : ℕ) (hk : k ≠ 0) : moment r 0 i k = 0 := by simp [moment,cut,hk]

theorem bounded (r : Rates) (n i : ℕ) : moment r n i 1 ≤ first r i ∧ moment r n i 2 ≤ second r i := by
  have hd := (drift_pos r).le
  have hup : 0 ≤ up r := r.birthChance.2.1
  have hdown : 0 ≤ down r := sub_nonneg.mpr r.birthChance.2.2
  induction n generalizing i with
  | zero => simp [first,second]; constructor <;> positivity
  | succ n ih =>
    cases i with
    | zero => simp [first,second]
    | succ i =>
      rw [first_recur,second_recur,first_poisson,second_poisson]
      have a := average_mono r (fun j => (ih j).1) i
      have b := average_mono r (fun j => (ih j).2) i
      constructor <;> linarith

end LeanQueueingTheory.MM1.Busy

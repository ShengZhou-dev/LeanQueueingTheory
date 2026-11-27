import LeanQueueingTheory.Queue.BusyMomentLimit

/-! # The unique polynomially bounded moments of the actual hitting index -/
namespace LeanQueueingTheory.MM1.Busy
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-- A downward-biased walk killed at zero has no nonzero nonnegative
subexponentially growing harmonic function vanishing at the boundary. -/
theorem harmonic_zero (r : Rates) (h : ℕ → ℝ) (z : h 0=0) (nn : ∀ i, 0 ≤ h i)
    (rec : ∀ i, h (i+1)=average r h i)
    (growth : ∀ a : ℝ, 1<a → Tendsto (fun n : ℕ => h n/a^n) atTop (𝓝 0)) :
    ∀ i, h i=0 := by
  by_cases e : up r=0
  · intro i; induction i with
    | zero => exact z
    | succ i ih => simpa [average,down,e,ih] using rec i
  have hp := lt_of_le_of_ne r.birthChance.2.1 (Ne.symm e)
  let a := down r/up r
  have ha : 1<a := (one_lt_div hp).mpr (sub_pos.mp (drift_pos r))
  have ar : a*up r=down r := div_mul_cancel₀ _ e
  have diff (n : ℕ) : h (n+1)-h n=a^n*h 1 := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      have eq := rec n
      unfold average at eq
      have tot : down r+up r=1 := by simp [down]
      apply mul_left_cancel₀ e
      calc
        up r*(h (n+2)-h (n+1)) = down r*(h (n+1)-h n) := by
          linarith only [eq,show (down r+up r)*h (n+1) = h (n+1) by rw [tot,one_mul]]
        _ = up r*(a^(n+1)*h 1) := by rw [ih,pow_succ,←ar]; ring
  have limit : Tendsto (fun n : ℕ => h (n+1)/a^n) atTop (𝓝 0) := by
    have t := ((growth a ha).comp (tendsto_add_atTop_nat 1)).mul_const a
    simp only [zero_mul] at t
    apply t.congr
    intro n
    change h (n+1)/a^(n+1)*a = _
    rw [pow_succ]
    field_simp [(zero_lt_one.trans ha).ne']
  have h1 : h 1 = 0 := by
    apply le_antisymm _ (nn 1)
    apply ge_of_tendsto' limit
    intro n
    apply (le_div_iff₀ (pow_pos (zero_lt_one.trans ha) _)).mpr
    linarith only [diff n,nn n,mul_comm (a^n) (h 1)]
  intro i
  induction i with
  | zero => exact z
  | succ i ih => simpa [ih,h1] using diff i

private theorem first_growth (r : Rates) {a : ℝ} (ha : 1<a) :
    Tendsto (fun n : ℕ => first r n/a^n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 ha).div_const (drift r)
  simpa [first,div_right_comm] using h

private theorem second_growth (r : Rates) {a : ℝ} (ha : 1<a) :
    Tendsto (fun n : ℕ => second r n/a^n) atTop (𝓝 0) := by
  have v := (tendsto_pow_const_div_const_pow_of_one_lt 2 ha).div_const ((drift r)^2)
  have w := ((tendsto_pow_const_div_const_pow_of_one_lt 1 ha).mul_const (4*up r*down r)).div_const ((drift r)^3)
  have h := v.add w
  simp only [zero_div,zero_mul,zero_add,pow_one] at h
  apply h.congr
  intro n
  dsimp only [second]
  ring

private theorem raw_zero (r : Rates) (k : ℕ) (nk : k ≠ 0) : raw r 0 k=0 := by
  have e (w : Innovation) : hit 0 w=0 := by
    classical
    have h : ∃ j, lengthAt j 0 w = 0 := ⟨0,rfl⟩
    rw [hit,dif_pos h]; exact Nat.le_zero.mp (Nat.find_min' h (show lengthAt 0 0 w = 0 from rfl))
  simp [raw,e,nk]

theorem hit_mean (r : Rates) (i : ℕ) : raw r i 1 = first r i := by
  let f := fun j => first r j-raw r j 1
  have nonneg (j) : 0 ≤ f j := sub_nonneg.mpr (le_of_tendsto' (first_limit r j).2 (fun n => (bounded r n j).1))
  have hr (j) : 0 ≤ raw r j 1 := integral_nonneg fun _ => by positivity
  have recur (j) : f (j+1)=average r f j := by
    change first r (j+1)-raw r (j+1) 1 = _
    rw [first_poisson r j,actual_first r j]
    simp only [f,average]; ring
  have h := harmonic_zero r f (by simp [f,first,raw_zero]) nonneg recur (fun a ha =>
    squeeze_zero (fun n => div_nonneg (nonneg _) (pow_nonneg (zero_lt_one.trans ha).le _))
      (fun n => div_le_div_of_nonneg_right (sub_le_self _ (hr n)) (pow_nonneg (zero_lt_one.trans ha).le _))
      (first_growth r ha)) i
  exact (sub_eq_zero.mp h).symm

theorem hit_second (r : Rates) (i : ℕ) : raw r i 2 = second r i := by
  let f := fun j => second r j-raw r j 2
  have nonneg (j) : 0 ≤ f j := sub_nonneg.mpr (le_of_tendsto' (second_limit r j).2 (fun n => (bounded r n j).2))
  have hr (j) : 0 ≤ raw r j 2 := integral_nonneg fun _ => by positivity
  have recur (j) : f (j+1)=average r f j := by
    change second r (j+1)-raw r (j+1) 2 = _
    rw [second_poisson r j,actual_second r j]
    simp only [f,average,hit_mean]; ring
  have h := harmonic_zero r f (by simp [f,second,raw_zero]) nonneg recur (fun a ha =>
    squeeze_zero (fun n => div_nonneg (nonneg _) (pow_nonneg (zero_lt_one.trans ha).le _))
      (fun n => div_le_div_of_nonneg_right (sub_le_self _ (hr n)) (pow_nonneg (zero_lt_one.trans ha).le _))
      (second_growth r ha)) i
  exact (sub_eq_zero.mp h).symm

end LeanQueueingTheory.MM1.Busy

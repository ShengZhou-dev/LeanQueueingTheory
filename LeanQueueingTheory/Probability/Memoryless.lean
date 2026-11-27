import LeanQueueingTheory.Probability.Exponential
import Mathlib.Tactic

/-! # Characterization of exponential lifetimes by memorylessness -/
namespace LeanQueueingTheory.Probability.Exponential
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

private theorem additive_linear {L : ℝ → ℝ} (hm : MonotoneOn L (Ici 0))
    (ha : ∀ x y, 0 ≤ x → 0 ≤ y → L (x+y) = L x + L y) {t : ℝ} (ht : 0 ≤ t) :
    L t = t*L 1 := by
  have hz : L 0 = 0 := by have := ha 0 0 le_rfl le_rfl; simpa using this
  have hc : 0 ≤ L 1 := hz ▸ hm (show 0 ∈ Ici (0 : ℝ) by norm_num) (by norm_num) zero_le_one
  have times (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : L (n*x) = n*L x := by
    induction n with
    | zero => simp [hz]
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,ha _ _ (by positivity) hx,ih,add_mul,one_mul]
  have ints (n : ℕ) : L n = n*L 1 := by simpa using times n 1 zero_le_one
  suffices bound : ∀ n : ℕ, (n : ℝ)*|L t-t*L 1| ≤ L 1 by
    by_contra h
    have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
    obtain ⟨n,hn⟩ := exists_nat_gt (L 1 / |L t-t*L 1|)
    exact (not_lt_of_ge (bound n)) ((div_lt_iff₀ hpos).mp hn)
  intro n
  let m := ⌊(n : ℝ)*t⌋₊
  have hlo : (m : ℝ) ≤ n*t := Nat.floor_le (by positivity)
  have hup : (n : ℝ)*t ≤ m+1 := (Nat.lt_floor_add_one _).le
  have h₁ := hm (show (m : ℝ) ∈ Ici 0 from (Nat.cast_nonneg m : (0 : ℝ) ≤ m)) (show (n : ℝ)*t ∈ Ici 0 by exact mul_nonneg (Nat.cast_nonneg _) ht) hlo
  have h₂ := hm (show (n : ℝ)*t ∈ Ici 0 by exact mul_nonneg (Nat.cast_nonneg _) ht)
    (show (m : ℝ)+1 ∈ Ici 0 from (add_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) zero_le_one : (0 : ℝ) ≤ m+1)) hup
  rw [ints,times _ _ ht] at h₁
  rw [times _ _ ht, ←Nat.cast_succ,ints,Nat.cast_succ] at h₂
  rw [←abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ←abs_mul, abs_le]
  constructor <;> nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right hlo hc,mul_le_mul_of_nonneg_right hup hc]

/-- If every conditioning event has positive probability and residual tails
equal the original tails, the probability measure is exactly exponential. -/
theorem eq_exp_of_memoryless (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < μ.real (Ioi t))
    (hmem : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      (cond μ (Ioi s)).real (Ioi (s+t)) = μ.real (Ioi t)) :
    ∃ r : ℝ, 0 < r ∧ μ = expMeasure r := by
  let S (t : ℝ) := μ.real (Ioi t)
  have hprob (t : ℝ) : S t = 1 - cdf μ t := by
    rw [cdf_eq_real, ←probReal_compl_eq_one_sub measurableSet_Iic,compl_Iic]
  have hs (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : S (x+y) = S x*S y := by
    have h := hmem x y hx hy
    rw [measureReal_def,cond_apply measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (le_add_of_nonneg_right hy)),
      ENNReal.toReal_mul, ENNReal.toReal_inv] at h
    change (S x)⁻¹*S (x+y) = S y at h
    rw [←h, ←mul_assoc, mul_inv_cancel₀ (hpos x hx).ne', one_mul]
  have hz : S 0 = 1 := by
    have h := hs 0 0 le_rfl le_rfl
    simp only [add_zero] at h
    exact (mul_left_cancel₀ (show S 0 ≠ 0 from (hpos 0 le_rfl).ne') (by simpa only [mul_one] using h.symm) : S 0 = 1)
  let L (t : ℝ) := -log (S t)
  have hL {t : ℝ} (ht : 0 ≤ t) : L t = t*L 1 := by
    apply additive_linear _ _ ht
    · intro x hx y hy hxy
      exact neg_le_neg (log_le_log (hpos y hy) (measureReal_mono (Ioi_subset_Ioi hxy)))
    · intro x y hx hy
      change -log (S (x+y)) = -log (S x) + -log (S y)
      rw [hs x y hx hy,log_mul (show S x ≠ 0 from (hpos x hx).ne') (show S y ≠ 0 from (hpos y hy).ne'),neg_add_rev,add_comm]
  have formula {t : ℝ} (ht : 0 ≤ t) : S t = exp (-(L 1*t)) := by
    rw [mul_comm (L 1),←hL ht]
    dsimp only [L]
    rw [neg_neg,exp_log (show 0 < S t from hpos t ht)]
  have hL₁ : 0 < L 1 := by
    have ha := (tendsto_cdf_atTop μ).eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨b,hb⟩ := eventually_atTop.mp ha
    let t := max 0 b
    have ht : 0 ≤ t := le_max_left _ _
    have hlt : S t < 1 := by rw [hprob]; have := hb t (le_max_right _ _); linarith
    rw [formula ht,exp_lt_one_iff] at hlt
    by_contra! h
    exact (not_lt_of_ge (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h ht))) hlt
  let := isProbabilityMeasure_expMeasure hL₁
  refine ⟨L 1, hL₁, Measure.eq_of_cdf _ _ ?_⟩
  ext t
  rw [cdf_expMeasure_eq hL₁]
  split_ifs with ht
  · have h := formula ht
    rw [hprob] at h
    linarith
  · have hzero := hprob 0
    rw [hz] at hzero
    have hle := monotone_cdf μ (le_of_not_ge ht)
    have hnn := cdf_nonneg μ t
    linarith

end LeanQueueingTheory.Probability.Exponential

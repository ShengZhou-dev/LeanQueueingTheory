import LeanQueueingTheory.Queue.ErlangLoss
import LeanQueueingTheory.Markov.BirthDeathProduct
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Common stationary balance weights for M/M/s and M/M/s/K
Service rates are expressed in units of a single server's service rate.
The finite-capacity model admits overload, while infinite capacity requires
the offered load to be smaller than the number of servers. -/
namespace LeanQueueingTheory.Queue.MultiServer
open MeasureTheory
open scoped NNReal
open ErlangLoss

variable (a : ℝ≥0) (s : ℕ)

noncomputable def coeff (n : ℕ) : ℝ :=
  if n < s then weight a n else weight a s * ((a : ℝ)/s)^(n-s)

theorem coeff_tail (j : ℕ) : coeff a s (s+j) = weight a s * ((a : ℝ)/s)^j := by
  simp [coeff]

theorem coeff_early {n : ℕ} (hn : n ≤ s) : coeff a s n = weight a n := by
  rcases hn.lt_or_eq with h|rfl
  · simp [coeff,h]
  · simp [coeff]

theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff a s n := by
  unfold coeff
  split_ifs
  · exact weight_nonneg _ _
  · exact mul_nonneg (weight_nonneg _ _) (pow_nonneg (by positivity) _)

theorem coeff_step (hs : 0 < s) (n : ℕ) :
    coeff a s (n+1) * (min (n+1) s : ℕ) = coeff a s n * a := by
  by_cases hn : n < s
  · have hn' : n+1 ≤ s := hn
    rw [min_eq_left hn', coeff_early _ _ hn', coeff_early _ _ hn.le, Nat.cast_succ]
    exact weight_step a n
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
    rw [min_eq_right (by omega), Nat.add_assoc, coeff_tail, coeff_tail, pow_succ]
    have hsr : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp [hsr]

noncomputable def rates (hs : 0 < s) (cap : Option ℕ) : BirthDeath.Rates where
  birth n := match cap with | none => a | some K => if n < K then a else 0
  death n := (min n s : ℕ)
  birth_nonneg n := by
    cases cap with
    | none => exact a.2
    | some K => dsimp only; split_ifs <;> positivity
  death_pos n := by exact_mod_cast lt_min (Nat.zero_lt_succ n) hs

theorem weights_infinite (hs : 0 < s) (n : ℕ) : (rates a s hs none).weight n = coeff a s n := by
  induction n with
  | zero => simp [BirthDeath.Rates.weight, coeff_early _ _ (Nat.zero_le s), weight]
  | succ n ih =>
    apply mul_right_cancel₀ ((rates a s hs none).death_pos n).ne'
    rw [← (rates a s hs none).weight_balance, ih]
    exact (coeff_step a s hs n).symm

theorem weights_finite (hs : 0 < s) (K n : ℕ) :
    (rates a s hs (some K)).weight n = if n ≤ K then coeff a s n else 0 := by
  induction n with
  | zero => simp [BirthDeath.Rates.weight, coeff_early _ _ (Nat.zero_le s), weight]
  | succ n ih =>
    apply mul_right_cancel₀ ((rates a s hs (some K)).death_pos n).ne'
    rw [← (rates a s hs (some K)).weight_balance, ih]
    change (if n ≤ K then coeff a s n else 0) * (if n < K then (a : ℝ) else 0) =
      (if n+1 ≤ K then coeff a s (n+1) else 0) * ↑(min (n+1) s)
    by_cases h : n < K
    · simp only [if_pos h.le, if_pos h, if_pos (show n+1 ≤ K from h)]
      exact (coeff_step a s hs n).symm
    · simp [h, show ¬n+1 ≤ K by omega]

theorem finite_normalizer (hs : 0 < s) (K : ℕ) :
    HasSum (rates a s hs (some K)).weight (∑ n ∈ Finset.range (K+1), coeff a s n) := by
  have he : (∑ n ∈ Finset.range (K+1), coeff a s n) =
      ∑ n ∈ Finset.range (K+1), (rates a s hs (some K)).weight n := by
    apply Finset.sum_congr rfl
    intro n hn
    simp [weights_finite, (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
  rw [he]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [weights_finite, if_neg (by simpa using hn)]

theorem finite_mass (hs : 0 < s) (K n : ℕ) :
    ((rates a s hs (some K)).pmf (finite_normalizer a s hs K).summable).toMeasure.real {n} =
      (if n ≤ K then coeff a s n else 0) / ∑ j ∈ Finset.range (K+1), coeff a s j := by
  rw [BirthDeath.Rates.singleton_mass, BirthDeath.Rates.mass,
    (finite_normalizer a s hs K).tsum_eq, weights_finite]

/-- Attempt rate (in service-rate units) times the probability of a free place. -/
theorem admitted_intensity (hs : 0 < s) (K : ℕ) :
    ∑ n ∈ Finset.range K, a * (rates a s hs (some K)).mass n =
      a*(1-(rates a s hs (some K)).mass K) := by
  let r := rates a s hs (some K)
  have hn : HasSum r.mass 1 := r.mass_normalized (finite_normalizer a s hs K).summable
  have he : HasSum r.mass (∑ n ∈ Finset.range (K+1), r.mass n) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp [r, BirthDeath.Rates.mass, weights_finite, show ¬n ≤ K by simpa using hn]
  have hsum := he.unique hn
  rw [Finset.sum_range_succ] at hsum
  rw [← Finset.mul_sum]
  congr 1
  linarith

noncomputable def delayNormalizer := (∑ n ∈ Finset.range s, weight a n) + weight a s / (1-(a : ℝ)/s)

theorem infinite_normalizer (hs : 0 < s) (hload : (a : ℝ) < s) :
    HasSum (rates a s hs none).weight (delayNormalizer a s) := by
  have hsl : 0 < (s : ℝ) := by exact_mod_cast hs
  have hg := (hasSum_geometric_of_lt_one (show 0 ≤ (a : ℝ)/s by positivity)
    ((div_lt_one hsl).mpr hload)).mul_left (weight a s)
  apply (hasSum_nat_add_iff' s).mp
  have he : (∑ n ∈ Finset.range s, (rates a s hs none).weight n) =
      ∑ n ∈ Finset.range s, weight a n := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [weights_infinite, coeff_early _ _ (Finset.mem_range.mp hn).le]
  simp_rw [he, weights_infinite, Nat.add_comm _ s, coeff_tail]
  simpa [delayNormalizer, div_eq_mul_inv] using hg

/-- In the scalar QBD with s servers, the interior drift condition is both
necessary and sufficient for a normalized stationary balance law. -/
theorem normalizable_iff (hs : 0 < s) :
    (∃ p : ℕ → ℝ, BirthDeath.GlobalBalance (rates a s hs none).birth (rates a s hs none).death p ∧
      HasSum p 1) ↔ (a : ℝ) < s := by
  constructor
  · rintro ⟨p, hp, hsum⟩
    by_contra! hu
    have hsr : (0 : ℝ) < s := by exact_mod_cast hs
    have ha : (0 : ℝ) < a := hsr.trans_le hu
    have hw : 0 < weight a s := by unfold weight; positivity
    have hl := ((rates a s hs none).summable_of_normalized hp hsum).tendsto_atTop_zero
    have hsmall := hl.eventually (gt_mem_nhds hw)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsmall
    have ht := hN (s+N) (Nat.le_add_left N s)
    change (rates a s hs none).weight (s+N) < weight a s at ht
    rw [weights_infinite, coeff_tail] at ht
    have hg : 1 ≤ ((a : ℝ)/s)^N := one_le_pow₀ ((one_le_div hsr).mpr hu)
    exact (not_lt_of_ge (by simpa using mul_le_mul_of_nonneg_left hg hw.le)) ht
  · intro hload
    exact ⟨_, (rates a s hs none).mass_balance,
      (rates a s hs none).mass_normalized (infinite_normalizer a s hs hload).summable⟩

noncomputable def erlangC := (weight a s / (1-(a : ℝ)/s)) / delayNormalizer a s

/-- Under the normalized balance law this is the probability of finding all
servers busy, including the states where customers are already waiting. -/
theorem busy_probability (hs : 0 < s) (hload : (a : ℝ) < s) :
    ((rates a s hs none).pmf (infinite_normalizer a s hs hload).summable).toMeasure.real
      (Set.Ici s) = erlangC a s := by
  let r := rates a s hs none
  have hn := infinite_normalizer a s hs hload
  have hz : delayNormalizer a s ≠ 0 := hn.tsum_eq ▸ (r.normalizer_pos hn.summable).ne'
  have he : Set.Ici s = (Finset.range s : Set ℕ)ᶜ := by ext n; simp
  rw [he, probReal_compl_eq_one_sub (Finset.measurableSet _), ← sum_measureReal_singleton]
  have lower (n : ℕ) (hmem : n ∈ Finset.range s) :
      (r.pmf hn.summable).toMeasure.real {n} = weight a n / delayNormalizer a s := by
    rw [BirthDeath.Rates.singleton_mass, BirthDeath.Rates.mass, hn.tsum_eq,
      weights_infinite, coeff_early _ _ (Finset.mem_range.mp hmem).le]
  rw [Finset.sum_congr rfl lower, ← Finset.sum_div]
  unfold erlangC
  apply (eq_div_iff hz).mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hz]
  unfold delayNormalizer
  ring

/-- The queue beyond the servers has a geometric stationary tail. -/
theorem mean_waiting_count (hs : 0 < s) (hload : (a : ℝ) < s) :
    HasSum (fun j : ℕ => (j : ℝ) * (rates a s hs none).mass (s+j))
      (erlangC a s * ((a : ℝ)/s)/(1-(a : ℝ)/s)) := by
  let ρ := (a : ℝ)/s
  have hr : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hlt : ρ < 1 := (div_lt_one (by exact_mod_cast hs)).mpr hload
  have hg := (hasSum_coe_mul_geometric_of_norm_lt_one (r := ρ)
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hr])).mul_left (weight a s / delayNormalizer a s)
  have hn := infinite_normalizer a s hs hload
  convert! hg using 1
  · ext j
    rw [BirthDeath.Rates.mass, hn.tsum_eq, weights_infinite, coeff_tail]
    dsimp [ρ]
    ring
  · change (weight a s / (1-ρ) / delayNormalizer a s)*ρ/(1-ρ) = _
    rw [div_eq_mul_inv ρ, ← inv_pow]
    ring

end LeanQueueingTheory.Queue.MultiServer

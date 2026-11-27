import LeanQueueingTheory.Queue.MultiServer
import LeanQueueingTheory.Markov.BoundedBirthDeath
import LeanQueueingTheory.Probability.MixedPoisson

/-! # Erlang C in a stationary M/M/s queue

Time is measured in mean single-server service times. A tagged FCFS arrival
finding n customers can enter service after max(0,n+1-s) completions.
Until that instant all s servers are busy. Later arrivals join behind it.
-/
namespace LeanQueueingTheory.Queue.MultiServer
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability LeanQueueingTheory.ContinuousTime
open scoped ENNReal NNReal
variable (a : ℝ≥0) (s : ℕ) (hs : 0 < s) (hload : (a : ℝ) < s)

noncomputable def proposalClock (cap : Option ℕ) : (rates a s hs cap).Clock where
  speed := a+s
  positive := add_pos_of_nonneg_of_pos zero_le (by exact_mod_cast hs)
  dominates n := by
    have hn : (min n s : ℝ) ≤ s := min_le_right _ _
    have hb : (rates a s hs cap).birth n ≤ a := by
      cases cap with
      | none => rfl
      | some K =>
        simp only [rates]
        split
        · exact le_rfl
        · exact a.coe_nonneg
    have hd : (rates a s hs cap).down n ≤ s := by
      cases n with
      | zero => simp [BirthDeath.Rates.down]
      | succ n => simpa only [BirthDeath.Rates.down,Nat.succ_ne_zero,if_false,rates,Nat.cast_min] using hn
    change _ ≤ (a:ℝ)+(s:ℝ)
    linarith

noncomputable abbrev steady := ((rates a s hs none).pmf (infinite_normalizer a s hs hload).summable).toMeasure

theorem stationary_delay_queue (t : ℝ≥0) :
    ((proposalClock a s hs none).transition t).Invariant (steady a s hs hload) :=
  (proposalClock a s hs none).stationary (infinite_normalizer a s hs hload).summable t

/-- Exactly k or more extra customers beyond the service stations. -/
theorem stationary_busy_tail (k : ℕ) : (steady a s hs hload).real (Ici (s+k)) =
    erlangC a s * ((a : ℝ)/s)^k := by
  let R := rates a s hs none
  let π := steady a s hs hload
  let ρ := (a:ℝ)/s
  have hρ : ρ < 1 := (div_lt_one (by exact_mod_cast hs)).mpr hload
  have hn := infinite_normalizer a s hs hload
  have coeff (n : ℕ) : π.real {s+n} = ErlangLoss.weight a s / delayNormalizer a s * ρ^n := by
    rw [BirthDeath.Rates.singleton_mass,BirthDeath.Rates.mass,hn.tsum_eq,weights_infinite,coeff_tail]
    ring
  have hc : erlangC a s * (1-ρ) = ErlangLoss.weight a s / delayNormalizer a s := by
    unfold erlangC
    rw [div_right_comm,div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hρ))]
  induction k with
  | zero => simpa using busy_probability a s hs hload
  | succ k ih =>
    let j := s+k
    have he : Ici j = {j} ∪ Ici (j+1) := by ext n; simp; omega
    have hd : Disjoint ({j} : Set ℕ) (Ici (j+1)) := Set.disjoint_left.mpr (fun n hn hn' => by
      change n = j at hn; change j+1 ≤ n at hn'; omega)
    have hb := measureReal_union (μ := π) hd (MeasurableSet.of_discrete)
    rw [← he,ih,coeff,← hc] at hb
    change π.real (Ici (j+1)) = _
    rw [pow_succ]
    linarith only [hb]

/-- Waiting-time tail in terms of the independent saturated service clock
and the equilibrium arrival state. Includes immediate service at time zero. -/
theorem fcfs_wait_tail (t : ℝ≥0) :
    ((poissonMeasure ((s : ℝ≥0)*t)).prod (steady a s hs hload)).real
      {z : ℕ × ℕ | s+z.1 ≤ z.2} = erlangC a s * Real.exp (-(((s : ℝ)-a)*t)) := by
  let π := steady a s hs hload
  let μ := poissonMeasure ((s : ℝ≥0)*t)
  let F := {z : ℕ × ℕ | s+z.1 ≤ z.2}
  have hm : Measurable (fun n : ℕ => π (Ici (s+n))) := .of_discrete
  calc
    _ = (∫⁻ n, π (Ici (s+n)) ∂μ).toReal := by rw [measureReal_def, Measure.prod_apply (.of_discrete : MeasurableSet F)]; rfl
    _ = ∫ n, π.real (Ici (s+n)) ∂μ := (integral_toReal hm.aemeasurable (ae_of_all _ (fun _ => measure_lt_top _ _))).symm
    _ = _ := by
      change (∫ n, (steady a s hs hload).real (Ici (s+n)) ∂poissonMeasure ((s:ℝ≥0)*t)) = _
      simp_rw [stationary_busy_tail,integral_const_mul,Randomization.poisson_pgf]
      congr 2
      change ((s : ℝ)*t)*((a : ℝ)/s-1) = _
      field_simp [show (s:ℝ) ≠ 0 by exact_mod_cast hs.ne']
      ring

end LeanQueueingTheory.Queue.MultiServer

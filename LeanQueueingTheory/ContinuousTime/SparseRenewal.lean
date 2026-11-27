import Mathlib.Probability.CDF
import LeanQueueingTheory.Probability.Poisson
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-! # Initialization and sparse superposition (theorem 2.6)
Unit deterministic gaps give arrival epochs 1, 2, ... under ordinary
initialization. Equilibrium initialization puts the next epoch uniformly in
the unit interval. These give different limits under the same time scaling. -/
namespace LeanQueueingTheory.ContinuousTime.SparseRenewal
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
open LeanQueueingTheory.Probability

/-- Number of positive integer epochs in (0,t], superposed over k streams. -/
noncomputable def ordinaryCount (k : ℕ) (t : ℝ) := k * ⌊t / (k : ℝ)⌋₊

theorem ordinary_eventually_zero (t : ℝ) :
    ∀ᶠ k : ℕ in atTop, ordinaryCount k t = 0 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max t 0)
  filter_upwards [eventually_ge_atTop m] with k hk
  have h : max t 0 < (k : ℝ) := hm.trans_le (by exact_mod_cast hk)
  have hkpos : 0 < (k : ℝ) := (le_max_right _ _).trans_lt h
  have ht : t / (k : ℝ) < 1 := (div_lt_one hkpos).mpr ((le_max_left _ _).trans_lt h)
  simp [ordinaryCount, Nat.floor_eq_zero.mpr ht]

/-- Even the probability of zero arrivals at a positive horizon cannot have the
positive-rate Poisson limit for these ordinary renewals. -/
theorem ordinary_void_not_poisson (t : ℝ≥0) (ht : 0 < t) :
    ¬ Tendsto (fun k : ℕ => (Measure.dirac (ordinaryCount k t)).real {0}) atTop
      (𝓝 ((Poisson.countLaw 1 t).real {0})) := by
  have h : Tendsto (fun k : ℕ => (Measure.dirac (ordinaryCount k t)).real {0}) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [ordinary_eventually_zero t] with k hk
    simp [hk, measureReal_def]
  intro hp
  have he := tendsto_nhds_unique h hp
  rw [Poisson.no_arrivals] at he
  have hpos : 0 < (t : ℝ) := ht
  have hlt : Real.exp (-(t : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
  simp only [NNReal.coe_one, one_mul] at he
  linarith

/-- The probability that none of k independent residual lifetimes is at most t/k. -/
theorem equilibrium_void_product (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) (t : ℝ) :
    (Measure.pi (fun _ : Fin k => μ)).real
      {f | ∀ i, t / (k : ℝ) < f i} = (1 - cdf μ (t / k)) ^ k := by
  let u := t / (k : ℝ)
  have he : {f : Fin k → ℝ | ∀ i, u < f i} = Set.univ.pi (fun _ => Ioi u) := by
    ext f
    simp [Set.mem_pi]
  change (Measure.pi _).real {f : Fin k → ℝ | ∀ i, u < f i} = _
  rw [he, measureReal_def, Measure.pi_pi]
  have hc := probReal_compl_eq_one_sub (μ := μ) (s := Iic u) measurableSet_Iic
  rw [compl_Iic, ← cdf_eq_real] at hc
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  exact congrArg (· ^ k) hc

/-- Poisson zero-count limit at a fixed horizon under the small-window
first-arrival probability asymptotic. -/
theorem equilibrium_void_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] (t a : ℝ)
    (h : Tendsto (fun k : ℕ => (k : ℝ) * cdf μ (t / k)) atTop (𝓝 a)) :
    Tendsto (fun k : ℕ => (Measure.pi (fun _ : Fin k => μ)).real
      {f | ∀ i, t / (k : ℝ) < f i}) atTop (𝓝 (Real.exp (-a))) := by
  simp_rw [equilibrium_void_product]
  have hh : Tendsto (fun k : ℕ => (k : ℝ) * (-cdf μ (t / k))) atTop (𝓝 (-a)) := by
    simpa using h.neg
  simpa [sub_eq_add_neg] using Real.tendsto_one_add_pow_exp_of_tendsto hh

end LeanQueueingTheory.ContinuousTime.SparseRenewal

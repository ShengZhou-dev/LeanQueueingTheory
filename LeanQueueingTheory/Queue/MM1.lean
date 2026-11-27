import LeanQueueingTheory.Markov.BirthDeath
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The normalized M/M/1 balance solution

For nonnegative arrival rate strictly below a positive service rate, we construct
the geometric probability measure and prove normalization, balance, and its mean.
This file does not construct the M/M/1 CTMC or prove convergence to stationarity.
-/
namespace LeanQueueingTheory.MM1

open MeasureTheory ProbabilityTheory

/-- Rates in the stable parameter regime, including zero arrival rate. -/
structure Rates where
  arrival : ℝ
  service : ℝ
  arrival_nonneg : 0 ≤ arrival
  service_pos : 0 < service
  stable : arrival < service

/-- Traffic intensity. -/
noncomputable def Rates.rho (r : Rates) : ℝ := r.arrival / r.service

theorem Rates.rho_nonneg (r : Rates) : 0 ≤ r.rho :=
  div_nonneg r.arrival_nonneg r.service_pos.le

theorem Rates.rho_lt_one (r : Rates) : r.rho < 1 :=
  (div_lt_one r.service_pos).mpr r.stable

/-- The success probability used by Mathlib's geometric measure is one minus the load. -/
noncomputable def Rates.success (r : Rates) : unitInterval :=
  ⟨1 - r.rho, sub_nonneg.mpr r.rho_lt_one.le, sub_le_self _ r.rho_nonneg⟩

theorem Rates.success_ne_zero (r : Rates) : r.success ≠ 0 := by
  intro h
  have hz : (r.success : ℝ) = 0 := congrArg Subtype.val h
  have hp := r.rho_lt_one
  change 1 - r.rho = 0 at hz
  linarith

/-- Candidate equilibrium law, reusing Mathlib's geometric probability measure. -/
noncomputable def distribution (r : Rates) : Measure ℕ := geometricMeasure r.success

instance (r : Rates) : IsProbabilityMeasure (distribution r) := by
  unfold distribution
  infer_instance

/-- Explicit probability of a system population of `n`. -/
noncomputable def mass (r : Rates) (n : ℕ) : ℝ := (1 - r.rho) * r.rho ^ n

theorem mass_nonneg (r : Rates) (n : ℕ) : 0 ≤ mass r n :=
  mul_nonneg (sub_nonneg.mpr r.rho_lt_one.le) (pow_nonneg r.rho_nonneg n)

/-- The explicit mass is the singleton mass of the probability measure. -/
theorem distribution_real_singleton (r : Rates) (n : ℕ) :
    (distribution r).real {n} = mass r n := by
  rw [distribution, geometricMeasure_real_singleton r.success_ne_zero]
  simp [Rates.success, mass, mul_comm]

/-- Normalization is proved as a convergent sum, not postulated. -/
theorem hasSum_mass (r : Rates) : HasSum (mass r) 1 := by
  change HasSum (fun n => (1 - r.rho) * r.rho ^ n) 1
  simpa [Rates.success, mul_comm] using
    hasSum_one_geometricMeasure r.success_ne_zero

theorem tsum_mass (r : Rates) : ∑' n, mass r n = 1 := (hasSum_mass r).tsum_eq

/-- Adjacent M/M/1 flow balance. The death rate at zero is irrelevant. -/
theorem detailedBalance (r : Rates) :
    BirthDeath.DetailedBalance (fun _ => r.arrival) (fun _ => r.service) (mass r) := by
  intro n
  have h : r.rho * r.service = r.arrival := div_mul_cancel₀ _ r.service_pos.ne'
  dsimp [mass]
  rw [pow_succ]
  calc
    (1 - r.rho) * r.rho ^ n * r.arrival =
        (1 - r.rho) * r.rho ^ n * (r.rho * r.service) := by rw [h]
    _ = (1 - r.rho) * (r.rho ^ n * r.rho) * r.service := by ring

/-- The geometric mass satisfies the boundary and interior balance equations. -/
theorem globalBalance (r : Rates) :
    BirthDeath.GlobalBalance (fun _ => r.arrival) (fun _ => r.service) (mass r) :=
  (detailedBalance r).globalBalance

/-- The first moment series converges to the usual mean population formula. -/
theorem hasSum_mean (r : Rates) :
    HasSum (fun n : ℕ => (n : ℝ) * mass r n) (r.rho / (1 - r.rho)) := by
  have hn : ‖r.rho‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg r.rho_nonneg]
    using r.rho_lt_one
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (1 - r.rho)
  have hd : 1 - r.rho ≠ 0 := ne_of_gt (sub_pos.mpr r.rho_lt_one)
  convert! h using 1
  · ext n
    dsimp [mass]
    ring
  · field_simp

theorem mean_eq (r : Rates) :
    ∑' n : ℕ, (n : ℝ) * mass r n = r.rho / (1 - r.rho) :=
  (hasSum_mean r).tsum_eq

/-- The same formula expressed directly in arrival and service rates. -/
theorem mean_eq_arrival_div_gap (r : Rates) :
    ∑' n : ℕ, (n : ℝ) * mass r n = r.arrival / (r.service - r.arrival) := by
  rw [mean_eq]
  dsimp [Rates.rho]
  have hs := r.service_pos.ne'
  have hg : r.service - r.arrival ≠ 0 := ne_of_gt (sub_pos.mpr r.stable)
  field_simp

/-- The population random variable is integrable under the geometric law. -/
theorem integrable_population (r : Rates) :
    Integrable (fun n : ℕ => (n : ℝ)) (distribution r) := by
  rw [distribution, integrable_geometricMeasure_iff r.success_ne_zero]
  simpa [Rates.success, mass, mul_comm, mul_left_comm, mul_assoc] using
    (hasSum_mean r).summable

/-- The series mean agrees with the measure-theoretic expectation. -/
theorem integral_population (r : Rates) :
    ∫ n : ℕ, (n : ℝ) ∂distribution r = r.rho / (1 - r.rho) := by
  rw [distribution, integral_geometricMeasure r.success_ne_zero]
  simpa [Rates.success, mass, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
    mean_eq r

/-- Uniqueness among normalized solutions of the adjacent balance equations.
This is algebraic uniqueness, not convergence of the queueing process. -/
theorem eq_mass_of_balance (r : Rates) {p : ℕ → ℝ}
    (hb : BirthDeath.DetailedBalance (fun _ => r.arrival) (fun _ => r.service) p)
    (hp : HasSum p 1) : p = mass r := by
  have form (n : ℕ) : p n = p 0 * r.rho ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        have step : p (n + 1) = p n * r.rho := by
          apply (mul_right_cancel₀ r.service_pos.ne')
          rw [mul_assoc, show r.rho * r.service = r.arrival from
            div_mul_cancel₀ _ r.service_pos.ne']
          exact (hb n).symm
        rw [step, ih, pow_succ, mul_assoc]
  have hs : HasSum p (p 0 * (1 - r.rho)⁻¹) := by
    convert! (hasSum_geometric_of_lt_one r.rho_nonneg r.rho_lt_one).mul_left (p 0)
      using 1
    exact funext form
  have hval := hp.unique hs
  have hd : 1 - r.rho ≠ 0 := ne_of_gt (sub_pos.mpr r.rho_lt_one)
  have hzero : p 0 = 1 - r.rho := by
    have he := congrArg (fun x : ℝ => x * (1 - r.rho)) hval
    simpa [mul_assoc, hd] using he.symm
  funext n
  rw [form, hzero]
  rfl

end LeanQueueingTheory.MM1

import LeanQueueingTheory.Markov.PhaseType
import LeanQueueingTheory.ContinuousTime.MarkovRenewal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Marked phase-type holding times in a Markov renewal process (§7.2)

Each arrival mark selects an initial transient-phase law. Exit intensities
are indexed by both the transient phase and the next arrival mark.
-/
namespace LeanQueueingTheory.Markov.PhaseType
open Matrix MeasureTheory ProbabilityTheory Set NormedSpace
open scoped NNReal ENNReal Matrix.Norms.Operator

structure MarkedRepresentation (J I : Type*) [Fintype J] [Fintype I] [DecidableEq I] where
  phases : TransientBlock I
  initial : Matrix J I ℝ
  exit : Matrix I J ℝ
  initial_nonneg : ∀ j i, 0 ≤ initial j i
  initial_sum : ∀ j, ∑ i, initial j i = 1
  exit_nonneg : ∀ i j, 0 ≤ exit i j
  off_diag : ∀ i k, i ≠ k → 0 ≤ phases.G i k
  transient : IsUnit phases.G
  rates : ∀ i, (∑ k, phases.G i k) + ∑ j, exit i j = 0
  substochastic : ∀ t, 0 ≤ t → ∀ i k, 0 ≤ phases.B t i k

namespace MarkedRepresentation
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
variable (R : MarkedRepresentation J I)

noncomputable def density (t : ℝ) : Matrix J J ℝ := R.initial * R.phases.B t * R.exit

theorem density_exp {t : ℝ} (ht : 0 ≤ t) :
    R.density t = R.initial * exp (t • R.phases.G) * R.exit := by
  rw [density,R.phases.exponential ht]

theorem density_nonneg {t : ℝ} (ht : 0 ≤ t) (j k : J) :
    0 ≤ R.density t j k := by
  simp only [density,Matrix.mul_apply]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Finset.sum_nonneg fun l _ =>
    mul_nonneg (R.initial_nonneg _ _) (R.substochastic t ht l i)) (R.exit_nonneg _ _)

/-- Summing over the mark selected at absorption gives a conservative phase generator. -/
theorem restarted_row (i : I) :
    ∑ k, (R.phases.G + R.exit * R.initial) i k = 0 := by
  simp only [Matrix.add_apply,Matrix.mul_apply,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k j => R.exit i j * R.initial j k)]
  simp only [←Finset.mul_sum,R.initial_sum,mul_one]
  exact R.rates i

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
variable {P : Measure Ω}

/-- A Markov renewal whose conditional transition law has the marked PH
density on the nonnegative holding-time axis (Lebesgue measure on the reals). -/
def Represents (M : ContinuousTime.MarkovRenewal P J) : Prop :=
  ∀ j k (t : ℝ≥0), M.kernel j ({k} ×ˢ Iic t) =
    ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (R.density u j k)

/-- The entire observed history conditions the next step only through the
current mark; the time and destination retain their joint PH law. -/
theorem history_step (M : ContinuousTime.MarkovRenewal P J) (h : R.Represents M)
    (n : ℕ) (k : J) (t : ℝ≥0) {H : Set (Fin (n+1) → J × ℝ≥0)} (hH : MeasurableSet H) :
    P (ContinuousTime.jumpHistory M.state M.epoch n ⁻¹' H ∩ {ω | M.state (n+1) ω = k ∧
      M.epoch (n+1) ω - M.epoch n ω ≤ t}) =
    ∫⁻ ω in ContinuousTime.jumpHistory M.state M.epoch n ⁻¹' H,
      ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal
        ((R.initial * exp (u • R.phases.G) * R.exit) (M.state n ω) k) ∂volume ∂P := by
  rw [M.next_state_holding n k t hH]
  apply lintegral_congr
  intro ω
  rw [h (M.state n ω) k t]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro u hu
  exact congrArg (fun A : Matrix J J ℝ => ENNReal.ofReal (A (M.state n ω) k)) (R.density_exp hu.1.le)

end MarkedRepresentation
end LeanQueueingTheory.Markov.PhaseType

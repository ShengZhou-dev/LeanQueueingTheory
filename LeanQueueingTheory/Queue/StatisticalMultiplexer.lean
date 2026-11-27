import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-! # Blocking in a modulated finite-capacity multiplexer (§7.6.1)

A uniformized offered-arrival clock has an independent mark. A proposal
becomes an arrival at the rate of the current environment phase. Sampling
these points weights each full state by its own arrival rate.
-/
namespace LeanQueueingTheory.Queue.StatisticalMultiplexer
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]

def offers (r : E → ℝ≥0) (F : Set E) : Set (E × ℝ) :=
  {z | z.1 ∈ F ∧ z.2 ∈ Ioc 0 (r z.1 : ℝ)}

theorem offers_meas [Countable E] (r : E → ℝ≥0) (F : Set E) : MeasurableSet (offers r F) :=
  (measurable_fst (MeasurableSet.of_discrete : MeasurableSet F)).inter
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd
      ((Measurable.of_discrete (f := fun i => (r i : ℝ))).comp measurable_fst)))

variable [Fintype E]

theorem offered_mass (π : Measure E) [IsProbabilityMeasure π] (r : E → ℝ≥0) (F : Set E)
    [DecidablePred (· ∈ F)] :
    (π.prod volume) (offers r F) = ∑ x, if x ∈ F then π {x}*(r x : ℝ≥0∞) else 0 := by
  rw [Measure.prod_apply (offers_meas r F),lintegral_fintype]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ F
  · have e : Prod.mk x ⁻¹' offers r F = Ioc 0 (r x : ℝ) := by ext; simp [offers,hx]
    simp [e,Real.volume_Ioc,hx,mul_comm]
  · have e : Prod.mk x ⁻¹' offers r F = ∅ := by ext; simp [offers,hx]
    simp [e,hx]

theorem blocking (π : Measure E) [IsProbabilityMeasure π] (r : E → ℝ≥0) (full : Set E)
    [DecidablePred (· ∈ full)] :
    (ProbabilityTheory.cond (π.prod volume) (offers r univ)) (Prod.fst ⁻¹' full) =
      (∑ x, if x ∈ full then π {x}*(r x : ℝ≥0∞) else 0)/(∑ x, π {x}*(r x : ℝ≥0∞)) := by
  classical
  have h : offers r univ ∩ Prod.fst ⁻¹' full = offers r full := by ext; simp [offers,and_comm]
  rw [cond_apply (offers_meas r univ),h,offered_mass,offered_mass]
  simp [div_eq_mul_inv,mul_comm]

/-- Mean offered rate of a two-state MMPP, from stationarity of its
switching chain (r1 goes to phase two, r2 to phase one). -/
theorem two_phase_rate {p q r₁ r₂ : ℝ} (switching : p*r₁=q*r₂) (norm : p+q=1)
    (positive : 0<r₁+r₂) (a₁ a₂ : ℝ) :
    p*a₁+q*a₂ = (a₁*r₂+a₂*r₁)/(r₁+r₂) := by
  apply (eq_div_iff positive.ne').mpr
  linear_combination (a₁-a₂)*switching + (a₁*r₂+a₂*r₁)*norm

/-- Back-substitution of one level in the finite block-tridiagonal
stationary equations. At the full boundary use next=0. -/
theorem level_elimination {A : Type*} [Ring A]
    (p q n up mid down C U : A) (next : n = q*C)
    (balance : p*up + q*mid + n*down = 0) (inv : (-(mid+C*down))*U=1) :
    q = p*(up*U) := by
  have cut : p*up = q*(-(mid+C*down)) := by
    rw [mul_neg,mul_add,←mul_assoc,←next]
    exact eq_neg_of_add_eq_zero_left (by rwa [←add_assoc])
  rw [←mul_assoc,cut,mul_assoc,inv,mul_one]

end LeanQueueingTheory.Queue.StatisticalMultiplexer

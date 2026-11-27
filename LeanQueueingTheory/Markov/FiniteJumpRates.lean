import LeanQueueingTheory.Markov.FiniteInvariant
import LeanQueueingTheory.Markov.UniformizedGenerator
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Realizing finite continuous-time jump rates

Every finite collection of nonnegative off-diagonal rates admits a common
Poisson proposal rate. The unused rate in each row is a self-transition.
-/
namespace LeanQueueingTheory.Markov.FiniteJumpRates
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
variable {E : Type*} [Fintype E] [DecidableEq E] (q : E → E → ℝ≥0)

private def off (i j : E) := if i = j then 0 else q i j
def exitRate (i : E) := ∑ j, off q i j
def speed := 1 + ∑ i, exitRate q i
theorem speed_pos : 0 < speed q := by unfold speed; positivity
theorem exit_le (i : E) : exitRate q i ≤ speed q :=
  (Finset.single_le_sum (fun j _ => (show 0 ≤ exitRate q j from zero_le)) (Finset.mem_univ i)).trans (le_add_self)
private def weight (i j : E) := (if i = j then speed q-exitRate q i else 0) + off q i j

noncomputable def row (i : E) : PMF E := PMF.ofFintype (fun j => (weight q i j / speed q : ℝ≥0)) (by
  rw [← ENNReal.ofNNReal_finsetSum, ← Finset.sum_div]
  simp only [weight,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  change (( (speed q - exitRate q i + exitRate q i) / speed q : ℝ≥0) : ℝ≥0∞) = 1
  rw [tsub_add_cancel_of_le (exit_le q i), div_self (speed_pos q).ne', ENNReal.coe_one])

variable [MeasurableSpace E] [MeasurableSingletonClass E]

noncomputable def kernel : Kernel E E where
  toFun i := (row q i).toMeasure
  measurable' := .of_discrete

instance : IsMarkovKernel (kernel q) where
  isProbabilityMeasure i := inferInstanceAs (IsProbabilityMeasure (row q i).toMeasure)

theorem singleton (i j : E) : ((kernel q) i).real {j} = (weight q i j : ℝ) / speed q := by
  rw [measureReal_def]
  change ((row q i).toMeasure {j}).toReal = _
  rw [PMF.toMeasure_apply_singleton _ j (measurableSet_singleton j)]
  rfl

/-- The rates of every off-diagonal jump and the negative diagonal exit rate
are obtained from the transition probabilities of the constructed chain. -/
theorem generator (i j : E) :
    HasDerivWithinAt (fun t : ℝ => (Uniformization.transition (kernel q) (speed q) t.toNNReal i).real {j})
      (if i = j then -(exitRate q i : ℝ) else (q i j : ℝ)) (Ici 0) 0 := by
  have h := Uniformization.generator (kernel q) (speed q) i {j}
  rw [singleton] at h
  convert h using 1
  have hc : (speed q : ℝ) ≠ 0 := (show 0 < (speed q : ℝ) from speed_pos q).ne'
  by_cases hij : i = j
  · subst j
    simp [weight,off,measureReal_def,NNReal.coe_sub (exit_le q i)]
    field_simp
    ring
  · simp [hij, weight, off, measureReal_def]
    field_simp

/-- Self-routing can be included in q. Its contributions cancel between the
incoming and outgoing sides of the balance equation. -/
def GlobalBalance (π : Measure E) : Prop :=
  ∀ j, ∑ i, π.real {i}*(q i j : ℝ) = π.real {j} * ∑ k, (q j k : ℝ)

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
private theorem total_exit (i : E) : ∑ j, (q i j:ℝ) = (exitRate q i : ℝ) + q i i := by
  have hh (j : E) : (q i j:ℝ) = (off q i j:ℝ) + (if i=j then (q i i:ℝ) else 0) := by
    by_cases h : i=j <;> simp [off,h]
  calc
    _ = ∑ j, ((off q i j:ℝ) + (if i=j then (q i i:ℝ) else 0)) := Finset.sum_congr rfl (fun j _ => hh j)
    _ = _ := by simp [Finset.sum_add_distrib,exitRate]

theorem scaled_row (i j : E) :
    (kernel q i).real {j} * (speed q:ℝ) =
      q i j + (if i=j then (speed q:ℝ) - ∑ k, (q i k : ℝ) else 0) := by
  rw [singleton,div_mul_cancel₀ _ (show (0:ℝ)<speed q from speed_pos q).ne']
  by_cases h : i=j
  · subst j
    simp [weight,off,total_exit,NNReal.coe_sub (exit_le q i)]
    ring
  · simp [weight,off,h]

theorem invariant_iff (π : Measure E) [IsProbabilityMeasure π] :
    (kernel q).Invariant π ↔ GlobalBalance q π := by
  rw [FiniteInvariant.balance_iff]
  apply forall_congr'
  intro j
  have hsum : (∑ i, π.real {i} * (kernel q i).real {j}) * (speed q:ℝ) =
      (∑ i, π.real {i}*(q i j : ℝ)) + π.real {j}*((speed q:ℝ)-∑ k, (q j k:ℝ)) := by
    rw [Finset.sum_mul]
    simp_rw [mul_assoc,scaled_row,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
    simp
  have hc : (speed q : ℝ) ≠ 0 := (show (0:ℝ)<speed q from speed_pos q).ne'
  constructor
  · intro hh
    rw [hh] at hsum
    linarith only [hsum]
  · intro hh
    apply mul_right_cancel₀ hc
    rw [hsum,hh]
    ring

theorem stationary (π : Measure E) [IsProbabilityMeasure π] (h : GlobalBalance q π) (t : ℝ≥0) :
    (Uniformization.transition (kernel q) (speed q) t).Invariant π :=
  Uniformization.invariant _ ((invariant_iff q π).mpr h) _

/-- Stationarity in continuous time implies the global balance equations
by differentiating the finite sum of incoming probabilities at time zero. -/
theorem stationary_iff (π : Measure E) [IsProbabilityMeasure π] :
    (∀ t, (Uniformization.transition (kernel q) (speed q) t).Invariant π) ↔ GlobalBalance q π := by
  refine ⟨fun h => ?_,stationary q π⟩
  apply (invariant_iff q π).mp
  apply (FiniteInvariant.balance_iff _ π).mpr
  intro j
  let K := kernel q
  let c := speed q
  let F := fun t : ℝ => ∑ i, π.real {i} * (Uniformization.transition K c t.toNNReal i).real {j}
  have deriv := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
    (Uniformization.generator K c i {j}).const_mul (π.real {i}))
  have row (i : E) : (Measure.dirac i).real {j} = if i=j then 1 else 0 := by
    by_cases h : i=j <;> simp [measureReal_def,h]
  have eq : F = fun _ => π.real {j} := by
    funext t
    let : IsMarkovKernel (Uniformization.transition K c t.toNNReal) := inferInstanceAs (IsMarkovKernel (Uniformization.mix K (LeanQueueingTheory.Probability.Poisson.countLaw c t.toNNReal)))
    exact (FiniteInvariant.balance_iff _ π).mp (h t.toNNReal) j
  change HasDerivWithinAt F _ (Ici 0) 0 at deriv
  rw [eq] at deriv
  have zero := (deriv.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    ((hasDerivWithinAt_const (0:ℝ) (Ici 0) (π.real {j})).derivWithin (uniqueDiffWithinAt_Ici 0))
  simp only [row,mul_sub,Finset.sum_sub_distrib,← mul_assoc,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at zero
  have hc : (c:ℝ) ≠ 0 := (show (0:ℝ)<c from speed_pos q).ne'
  apply mul_right_cancel₀ hc
  rw [Finset.sum_mul]
  convert sub_eq_zero.mp zero using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end LeanQueueingTheory.Markov.FiniteJumpRates

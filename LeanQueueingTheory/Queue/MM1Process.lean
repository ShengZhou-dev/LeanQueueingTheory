import LeanQueueingTheory.Queue.MM1
import LeanQueueingTheory.Markov.UniformizedGenerator
import LeanQueueingTheory.Markov.ReversibleKernel
import Mathlib.Probability.Distributions.Bernoulli

/-! # A sample-path M/M/1 queue and its stationary distribution

The common clock proposes either a birth or a service completion. A service
proposal at an empty queue keeps its length at zero. Detailed balance gives
an invariant probability for the actual continuous-time transitions.
-/
namespace LeanQueueingTheory.MM1
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Markov LeanQueueingTheory.ContinuousTime
open scoped ENNReal NNReal

namespace Rates
variable (r : Rates)
noncomputable def speed : ℝ≥0 := ⟨r.arrival+r.service, add_nonneg r.arrival_nonneg r.service_pos.le⟩
theorem speed_pos : 0 < r.speed := add_pos_of_nonneg_of_pos r.arrival_nonneg r.service_pos

noncomputable def birthChance : unitInterval :=
  ⟨r.arrival/r.speed, div_nonneg r.arrival_nonneg r.speed.coe_nonneg,
    (div_le_one (show 0 < (r.speed : ℝ) from r.speed_pos)).mpr (le_add_of_nonneg_right r.service_pos.le)⟩

theorem scaled_birth : (r.speed : ℝ) * r.birthChance = r.arrival := by
  change (r.speed : ℝ) * (r.arrival/r.speed) = _
  field_simp [(show 0 < (r.speed : ℝ) from r.speed_pos).ne']

theorem scaled_death : (r.speed : ℝ) * (1-(r.birthChance : ℝ)) = r.service := by
  rw [mul_sub,mul_one,r.scaled_birth]
  change r.arrival + r.service - r.arrival = _
  ring

end Rates

def step (n : ℕ) (birth : Bool) := if birth then n+1 else n-1

noncomputable def embedded (r : Rates) : Kernel ℕ ℕ where
  toFun i := bernoulliMeasure (i+1) (i-1) r.birthChance
  measurable' := .of_discrete

instance (r : Rates) : IsMarkovKernel (embedded r) where
  isProbabilityMeasure i := inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure (i+1) (i-1) r.birthChance))

private theorem row (r : Rates) (i j : ℕ) : ((embedded r) i).real {j} =
    if i+1=j then (r.birthChance : ℝ) else if i-1=j then 1-(r.birthChance : ℝ) else 0 := by
  change (bernoulliMeasure (i+1) (i-1) r.birthChance).real {j} = _
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  simp only [Set.mem_singleton_iff,unitInterval.coe_toNNReal,unitInterval.coe_symm_eq]
  split_ifs <;> first | rfl | omega

theorem embedded_reversible (r : Rates) : (embedded r).IsReversible (distribution r) := by
  apply (Reversibility.singleton_iff _ _).mpr
  intro i j
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  simp only [ENNReal.toReal_mul]
  change (distribution r).real {i} * ((embedded r) i).real {j} =
    (distribution r).real {j} * ((embedded r) j).real {i}
  rw [distribution_real_singleton,distribution_real_singleton,row,row]
  have adj (k : ℕ) : mass r k * (r.birthChance : ℝ) = mass r (k+1) * (1-(r.birthChance : ℝ)) := by
    apply mul_left_cancel₀ (show (r.speed : ℝ) ≠ 0 from (show 0 < (r.speed : ℝ) from r.speed_pos).ne')
    calc
      _ = mass r k * r.arrival := by rw [← r.scaled_birth]; ring
      _ = mass r (k+1) * r.service := detailedBalance r k
      _ = _ := by rw [← r.scaled_death]; ring
  by_cases he : i=j
  · subst j; rfl
  by_cases h : i+1=j
  · subst j
    simp [adj,show i+1+1 ≠ i by omega]
  by_cases hj : j+1=i
  · subst i
    simp [adj,show j+1+1 ≠ j by omega]
  simp [h,hj,show i-1 ≠ j by omega,show j-1 ≠ i by omega]

noncomputable abbrev transition (r : Rates) := Uniformization.transition (embedded r) r.speed

theorem stationary (r : Rates) (t : ℝ≥0) : (transition r t).Invariant (distribution r) :=
  Uniformization.invariant _ (embedded_reversible r).invariant _

/-- The off-diagonal clock rates are the arrival and service rates. At level
zero only arrivals change the queue. -/
theorem jump_rate (r : Rates) (i j : ℕ) (hne : i ≠ j) :
    HasDerivWithinAt (fun t : ℝ => (transition r t.toNNReal i).real {j})
      (if i+1 = j then r.arrival else if i-1 = j then r.service else 0) (Ici 0) 0 := by
  have h := Uniformization.generator (embedded r) r.speed i {j}
  rw [row] at h
  simp [measureReal_def,hne] at h
  split_ifs at h ⊢ <;> simp_all [r.scaled_birth,r.scaled_death] <;> exact h

noncomputable abbrev marks (r : Rates) := bernoulliMeasure true false r.birthChance

theorem step_law (r : Rates) (i : ℕ) : HasLaw (step i) ((embedded r) i) (marks r) :=
  ⟨Measurable.of_discrete.aemeasurable,map_bernoulliMeasure' true false Measurable.of_discrete r.birthChance⟩

theorem length_after (r : Rates) (i n : ℕ) :
    HasLaw (MarkedChain.after step n i) (((embedded r)^n) i) (Measure.infinitePi (fun _ : ℕ => marks r)) :=
  MarkedChain.kernel_law step (fun _ => .of_discrete) (marks r) (embedded r) (step_law r) n i

end LeanQueueingTheory.MM1

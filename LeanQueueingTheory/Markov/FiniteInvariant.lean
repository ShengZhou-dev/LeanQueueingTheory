import Mathlib.Probability.Kernel.Invariance
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # Balance and uniqueness for finite stochastic kernels -/
namespace LeanQueueingTheory.Markov.FiniteInvariant
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {E : Type*} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem comp_singleton (K : Kernel E E) [IsMarkovKernel K] (π : Measure E) [IsProbabilityMeasure π] (j : E) :
    (K ∘ₘ π).real {j} = ∑ i, π.real {i} * (K i).real {j} := by
  rw [measureReal_def,Measure.bind_apply (measurableSet_singleton j) K.aemeasurable,lintegral_fintype,
    ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  simp only [measureReal_def,ENNReal.toReal_mul,mul_comm]

theorem balance_iff (K : Kernel E E) [IsMarkovKernel K] (π : Measure E) [IsProbabilityMeasure π] :
    K.Invariant π ↔ ∀ j, ∑ i, π.real {i}*(K i).real {j} = π.real {j} := by
  simp_rw [← comp_singleton]
  constructor
  · intro h j; exact congrArg (fun m : Measure E => m.real {j}) h
  · intro h
    exact Measure.ext_of_singleton (fun j => by rw [← ofReal_measureReal, h,ofReal_measureReal])

theorem real_sum_one (π : Measure E) [IsProbabilityMeasure π] : ∑ i : E, π.real {i} = 1 := by
  rw [sum_measureReal_singleton,Finset.coe_univ]; simp

/-- A strictly positive stationary distribution is unique if each state can
reach each other state through positive transitions. A second stationary
density attains a minimum; zero excess at this minimum propagates backwards. -/
theorem unique (K : Kernel E E) [IsMarkovKernel K] (π ν : Measure E) [IsProbabilityMeasure π]
    [IsProbabilityMeasure ν] (hπ : K.Invariant π) (hν : K.Invariant ν) (hp : ∀ i : E, 0 < π.real {i})
    (reach : ∀ i j, Relation.ReflTransGen (fun i j => 0 < (K i).real {j}) i j) : ν = π := by
  classical
  have : Nonempty E := nonempty_of_isProbabilityMeasure π
  obtain ⟨o,_,ho⟩ := Finset.exists_min_image Finset.univ (fun i : E => ν.real {i}/π.real {i}) Finset.univ_nonempty
  let c := ν.real {o}/π.real {o}
  let d := fun i : E => ν.real {i}-c*π.real {i}
  have hd (i : E) : 0 ≤ d i := sub_nonneg.mpr ((le_div_iff₀ (hp i)).mp (ho i (Finset.mem_univ i)))
  have hzero : d o = 0 := by simp [d,c,div_mul_cancel₀ _ (hp o).ne']
  have balance (j : E) : ∑ i, d i*(K i).real {j} = d j := by
    simp only [d,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,
      (balance_iff K ν).mp hν,(balance_iff K π).mp hπ]
  have pred {i j : E} (hij : 0 < (K i).real {j}) (hj : d j = 0) : d i = 0 := by
    have hh := Finset.single_le_sum (f := fun k : E => d k * (K k).real {j})
      (fun k _ => mul_nonneg (hd k) measureReal_nonneg) (Finset.mem_univ i)
    rw [balance,hj] at hh
    exact le_antisymm (nonpos_of_mul_nonpos_left hh hij) (hd i)
  have propagate {i j : E} (hij : Relation.ReflTransGen (fun i j => 0 < (K i).real {j}) i j) : d j = 0 → d i = 0 := by
    induction hij with
    | refl => exact id
    | tail _ h ih => exact fun hj => ih (pred h hj)
  have mass (i : E) : ν.real {i} = c*π.real {i} := sub_eq_zero.mp (propagate (reach i o) hzero)
  have hc : c=1 := by
    have h := real_sum_one ν
    simp only [mass,← Finset.mul_sum,real_sum_one,mul_one] at h
    exact h
  apply Measure.ext_of_singleton
  intro i
  rw [← ofReal_measureReal, mass,hc,one_mul,ofReal_measureReal]

end LeanQueueingTheory.Markov.FiniteInvariant

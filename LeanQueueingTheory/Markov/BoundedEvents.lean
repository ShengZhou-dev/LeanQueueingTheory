import LeanQueueingTheory.Markov.InvariantUniqueness
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Countably many states with finitely many labeled jump mechanisms

The label law is defined before taking its image on the state space. Thus a
customer routed back to its own node still generates a labeled event, even
though its population vector does not change.
-/
namespace LeanQueueingTheory.Markov
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

structure BoundedEvents (E L : Type*) [Fintype L] where
  rate : E → L → ℝ≥0
  move : E → L → E
  speed : ℝ≥0
  positive : 0 < speed
  bound : ∀ i, ∑ l, rate i l ≤ speed

namespace BoundedEvents
variable {E L : Type*} [Fintype L] (J : BoundedEvents E L)

def idle (i : E) := J.speed - ∑ l, J.rate i l

def intensity (i : E) : Option L → ℝ≥0
  | none => J.idle i
  | some l => J.rate i l

def target (i : E) : Option L → E
  | none => i
  | some l => J.move i l

theorem total (i : E) : ∑ l, J.intensity i l = J.speed := by
  rw [Fintype.sum_option]
  exact tsub_add_cancel_of_le (J.bound i)

noncomputable def labels (i : E) : PMF (Option L) := PMF.ofFintype
  (fun l => ((J.intensity i l / J.speed : ℝ≥0) : ℝ≥0∞)) (by
    rw [← ENNReal.ofNNReal_finsetSum,← Finset.sum_div,J.total,div_self J.positive.ne',ENNReal.coe_one])

variable [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]

noncomputable def kernel : Kernel E E where
  toFun i := ((J.labels i).map (J.target i)).toMeasure
  measurable' := .of_discrete

instance : IsMarkovKernel J.kernel where
  isProbabilityMeasure i := inferInstanceAs (IsProbabilityMeasure ((J.labels i).map (J.target i)).toMeasure)

open Classical in
theorem scaled_row (i j : E) :
    J.kernel i {j} * (J.speed : ℝ≥0∞) =
      (∑ l, if J.move i l = j then (J.rate i l : ℝ≥0∞) else 0) +
        (if i=j then (J.idle i : ℝ≥0∞) else 0) := by
  classical
  change ((J.labels i).map (J.target i)).toMeasure {j} * _ = _
  rw [PMF.toMeasure_apply_singleton _ j (measurableSet_singleton _),PMF.map_apply,tsum_fintype,Finset.sum_mul]
  have eq (l : Option L) : (if j=J.target i l then J.labels i l else 0) * (J.speed:ℝ≥0∞) =
      if J.target i l = j then (J.intensity i l:ℝ≥0∞) else 0 := by
    by_cases he : j=J.target i l
    · rw [if_pos he,if_pos he.symm]
      change ((J.intensity i l/J.speed:ℝ≥0):ℝ≥0∞)*(J.speed:ℝ≥0∞) = _
      rw [← ENNReal.coe_mul,div_mul_cancel₀ _ J.positive.ne']
    · simp [he,Ne.symm he]
  simp_rw [eq]
  rw [Fintype.sum_option,add_comm]
  rfl

theorem positive_step (i : E) (l : L) (h : 0 < J.rate i l) : 0 < J.kernel i {J.move i l} := by
  classical
  let j := J.move i l
  have hs := J.scaled_row i j
  have term : (J.rate i l:ℝ≥0∞) ≤ ∑ k, if J.move i k = j then (J.rate i k:ℝ≥0∞) else 0 := by
    simpa [j] using
      (Finset.single_le_sum (f := fun k => if J.move i k = j then (J.rate i k:ℝ≥0∞) else 0)
        (fun k _ => zero_le) (Finset.mem_univ l))
  by_contra! hz
  rw [nonpos_iff_eq_zero.mp hz,zero_mul] at hs
  exact (ENNReal.coe_pos.mpr h).not_ge ((term.trans (le_add_right le_rfl)).trans_eq hs.symm)

/-- Every positive-rate label is visible with positive probability at unit
time, by considering the event that the proposal clock ticks exactly once. -/
theorem positive_move (i : E) (l : L) (h : 0 < J.rate i l) :
    0 < Uniformization.transition J.kernel J.speed 1 i {J.move i l} := by
  classical
  let j := J.move i l
  have hk : 0 < J.kernel i {j} := J.positive_step i l h
  rw [Uniformization.transition,Uniformization.mix_apply _ _ _ (measurableSet_singleton _),lintegral_countable']
  have hp : 0 < (LeanQueueingTheory.Probability.Poisson.countLaw J.speed 1).real {1} := by
    rw [LeanQueueingTheory.Probability.Poisson.countLaw_singleton]
    simp only [NNReal.coe_one,mul_one,pow_one,Nat.factorial_one,Nat.cast_one,div_one]
    exact mul_pos (Real.exp_pos _) J.positive
  apply lt_of_lt_of_le _ (ENNReal.le_tsum 1)
  rw [pow_one]
  exact ENNReal.mul_pos hk.ne' (fun hz => by simp [measureReal_def,hz] at hp)

variable [DecidableEq E]

noncomputable def incoming (π : Measure E) (j : E) (l : L) :=
  ∑' i : E, if J.move i l = j then π {i} * (J.rate i l:ℝ≥0∞) else 0

theorem invariant (π : Measure E) [IsProbabilityMeasure π]
    (h : ∀ j, ∑ l, J.incoming π j l = π {j} * ∑ l, (J.rate j l:ℝ≥0∞)) :
    J.kernel.Invariant π := by
  classical
  apply Measure.ext_of_singleton
  intro j
  rw [Measure.bind_apply (measurableSet_singleton _) J.kernel.aemeasurable,lintegral_countable']
  have hc : (J.speed:ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr J.positive.ne'
  apply (ENNReal.mul_left_inj hc ENNReal.coe_ne_top).mp
  rw [← ENNReal.tsum_mul_right]
  have row (i : E) : J.kernel i {j} * π {i} * (J.speed:ℝ≥0∞) =
      (∑ l, if J.move i l = j then π {i} * (J.rate i l:ℝ≥0∞) else 0) +
      (if i=j then π {i} * (J.idle i:ℝ≥0∞) else 0) := by
    rw [mul_comm (J.kernel i {j}),mul_assoc,J.scaled_row,mul_add,Finset.mul_sum]
    simp only [mul_ite,mul_zero]
  simp only [row,ENNReal.tsum_add,Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),tsum_ite_eq]
  change (∑ l, J.incoming π j l) + _ = _
  rw [h,← mul_add,← ENNReal.ofNNReal_finsetSum,← ENNReal.coe_add,add_comm _ (J.idle j),idle,tsub_add_cancel_of_le (J.bound j)]

theorem stationary (π : Measure E) [IsProbabilityMeasure π]
    (h : ∀ j, ∑ l, J.incoming π j l = π {j} * ∑ l, (J.rate j l:ℝ≥0∞)) (t : ℝ≥0) :
    (Uniformization.transition J.kernel J.speed t).Invariant π :=
  Uniformization.invariant _ (J.invariant π h) _

end BoundedEvents
end LeanQueueingTheory.Markov

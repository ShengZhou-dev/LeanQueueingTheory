import LeanQueueingTheory.Markov.BirthDeathProduct
import LeanQueueingTheory.Markov.ReversibleKernel
import LeanQueueingTheory.Markov.UniformizedGenerator

/-! # Birth–death chains with bounded total jump rates

Normalization of the product weights gives an invariant distribution of the
actual Poisson-driven process. The bound supplies a nonexplosive proposal
clock, also when a birth rate vanishes or the capacity is finite.
-/
namespace LeanQueueingTheory.BirthDeath.Rates
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Markov
open scoped ENNReal NNReal

def down (r : Rates) (n : ℕ) : ℝ := if n = 0 then 0 else r.death n

theorem down_nonneg (r : Rates) (n : ℕ) : 0 ≤ r.down n := by
  cases n with
  | zero => simp [down]
  | succ n => simpa [down] using (r.death_pos n).le

structure Clock (r : Rates) where
  speed : ℝ≥0
  positive : 0 < speed
  dominates : ∀ n, r.birth n + r.down n ≤ speed

namespace Clock
variable {r : Rates} (C : Clock r)

private noncomputable def upProb (i : ℕ) := r.birth i / C.speed
private noncomputable def downProb (i : ℕ) := r.down i / C.speed
private noncomputable def stayProb (i : ℕ) := 1-C.upProb i-C.downProb i

private theorem probs (i : ℕ) : 0 ≤ C.upProb i ∧ 0 ≤ C.downProb i ∧ 0 ≤ C.stayProb i := by
  have hc : 0 < (C.speed : ℝ) := C.positive
  refine ⟨div_nonneg (r.birth_nonneg i) hc.le,div_nonneg (r.down_nonneg i) hc.le,?_⟩
  have h := (div_le_one hc).mpr (C.dominates i)
  rw [add_div] at h
  unfold stayProb upProb downProb
  linarith

noncomputable def kernel : Kernel ℕ ℕ where
  toFun i := ENNReal.ofReal (C.upProb i) • Measure.dirac (i+1) +
    ENNReal.ofReal (C.downProb i) • Measure.dirac (i-1) + ENNReal.ofReal (C.stayProb i) • Measure.dirac i
  measurable' := .of_discrete

instance : IsMarkovKernel C.kernel where
  isProbabilityMeasure i := by
    constructor
    change (_ + _ + _ : Measure ℕ) univ = 1
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_add (C.probs i).1 (C.probs i).2.1,
      ← ENNReal.ofReal_add (add_nonneg (C.probs i).1 (C.probs i).2.1) (C.probs i).2.2]
    simp [stayProb]

private theorem row {i j : ℕ} (hne : i ≠ j) : (C.kernel i).real {j} =
    if i+1 = j then C.upProb i else if i-1 = j then C.downProb i else 0 := by
  change (ENNReal.ofReal (C.upProb i) • Measure.dirac (i+1) + ENNReal.ofReal (C.downProb i) • Measure.dirac (i-1) +
    ENNReal.ofReal (C.stayProb i) • Measure.dirac i : Measure ℕ).real {j} = _
  rw [measureReal_def]
  simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply',
    measurableSet_singleton,Set.indicator_apply,Set.mem_singleton_iff,Pi.one_apply,hne,if_false,mul_zero,add_zero]
  by_cases h : i+1 = j
  · simp [h,show i-1 ≠ j by omega,ENNReal.toReal_ofReal (C.probs i).1]
  · by_cases h' : i-1=j <;> simp [h,h',ENNReal.toReal_ofReal (C.probs i).2.1]

/-- Every normalized detailed balance law is reversible for the proposal
kernel. Self-transitions require no cancellation at the empty boundary. -/
theorem reversible (π : Measure ℕ) [IsProbabilityMeasure π]
    (h : DetailedBalance r.birth r.death (fun i => π.real {i})) : C.kernel.IsReversible π := by
  apply (Reversibility.singleton_iff _ _).mpr
  intro i j
  by_cases he : i=j
  · subst j; rfl
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  simp only [ENNReal.toReal_mul]
  change π.real {i} * (C.kernel i).real {j} = π.real {j} * (C.kernel j).real {i}
  rw [C.row he,C.row (Ne.symm he)]
  have adj (n : ℕ) : π.real {n} * C.upProb n = π.real {n+1} * C.downProb (n+1) := by
    simp only [upProb,downProb,down,Nat.add_one_ne_zero,if_false,← mul_div_assoc,h n]
  by_cases hij : i+1=j
  · subst j
    simp [adj,show i+1+1 ≠ i by omega]
  by_cases hji : j+1=i
  · subst i
    simp [adj,show j+1+1 ≠ j by omega]
  simp [hij,hji,show i-1 ≠ j by omega,show j-1 ≠ i by omega]

noncomputable abbrev transition (t : ℝ≥0) := Uniformization.transition C.kernel C.speed t

theorem stationary (hs : Summable r.weight) (t : ℝ≥0) :
    (C.transition t).Invariant (r.pmf hs).toMeasure := by
  apply Uniformization.invariant
  apply (C.reversible _ ?_).invariant
  intro n
  simpa only [r.singleton_mass] using r.mass_balance.detailedBalance n

theorem jump_rate {i j : ℕ} (hne : i ≠ j) :
    HasDerivWithinAt (fun t : ℝ => (C.transition t.toNNReal i).real {j})
      (if i+1=j then r.birth i else if i-1=j then r.down i else 0) (Ici 0) 0 := by
  have h := Uniformization.generator C.kernel C.speed i {j}
  rw [C.row hne] at h
  have hc := (show 0 < (C.speed : ℝ) from C.positive).ne'
  have hz : (Measure.dirac i).real {j} = 0 := by simp [measureReal_def,hne]
  rw [hz,sub_zero] at h
  convert h using 1
  split_ifs <;> simp only [upProb,downProb,mul_zero] <;> field_simp

end Clock
end LeanQueueingTheory.BirthDeath.Rates

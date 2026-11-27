import LeanQueueingTheory.Markov.CountableCycles

/-! # Cycle products versus stationary observation laws on arbitrary time grids -/
namespace LeanQueueingTheory.Markov.Reversibility
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- Successive states and the elapsed times between observations. -/
inductive TimedWalk (E : Type*) : E → E → Type _
  | nil (i : E) : TimedWalk E i i
  | step {i j k : E} (lag : ℝ≥0) (pos : 0 < lag) (tail : TimedWalk E j k) : TimedWalk E i k

namespace TimedWalk
variable {E : Type*}

def append : {i j k : E} → TimedWalk E i j → TimedWalk E j k → TimedWalk E i k
  | _,_,_, .nil _, q => q
  | _,_,_, .step t h p,q => .step t h (p.append q)

def reverse : {i j : E} → TimedWalk E i j → TimedWalk E j i
  | _,_,.nil i => .nil i
  | i,_, .step t h p => p.reverse.append (.step t h (.nil i))

def probability (q : ℝ≥0 → E → E → ℝ) : {i j : E} → TimedWalk E i j → ℝ
  | _,_, .nil _ => 1
  | i,_, @step _ _ j _ t _ p => q t i j*p.probability q

theorem probability_append (q : ℝ≥0 → E → E → ℝ) {i j k : E}
    (u : TimedWalk E i j) (v : TimedWalk E j k) :
    (u.append v).probability q = u.probability q*v.probability q := by
  induction u with
  | nil => simp [append,probability]
  | step _ _ _ ih => simp [append,probability,ih,mul_assoc]

end TimedWalk
variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]

/-- The stationary Markov probability of a grid word is initial mass times
the conditional transition probabilities. Reversal reverses both the states
and their intervening lags. No uniform bound on jump rates is needed when
the process is given by its transition functions as in (5.2.2). -/
theorem continuous_cycle_criterion (P : ℝ≥0 → Kernel E E) [∀ t, IsMarkovKernel (P t)]
    (π : Measure E) [IsProbabilityMeasure π] (stationary : ∀ t, (P t).Invariant π) (o : E)
    (conn : ∀ t, 0<t → Communicates (entry (P t))) :
    (∀ t, 0<t → CycleCondition (entry (P t))) ↔
      ∀ {i j}, ∀ w : TimedWalk E i j,
        π.real {i}*w.probability (fun t => entry (P t)) =
          π.real {j}*w.reverse.probability (fun t => entry (P t)) := by
  constructor
  · intro h i j w
    have det (t) (ht : 0<t) := (detailed_real_iff (P t) π).mpr
      ((countable_cycle_criterion (P t) π (stationary t) o (conn t ht)).mp (h t ht))
    induction w with
    | nil => rfl
    | @step i j k t ht u ih =>
      simp only [TimedWalk.probability,TimedWalk.reverse,TimedWalk.probability_append,mul_one]
      calc
        π.real {i}*(entry (P t) i j*u.probability _) =
            (π.real {i}*entry (P t) i j)*u.probability _ := by ring
        _ = entry (P t) j i*(π.real {j}*u.probability _) := by rw [det t ht i j]; ring
        _ = _ := by rw [ih]; ring
  · intro h t ht
    apply (countable_cycle_criterion (P t) π (stationary t) o (conn t ht)).mpr
    apply (detailed_real_iff ..).mp
    intro i j
    simpa [TimedWalk.probability,TimedWalk.reverse,TimedWalk.append] using
      h (TimedWalk.step (i := i) t ht (.nil j))

end LeanQueueingTheory.Markov.Reversibility

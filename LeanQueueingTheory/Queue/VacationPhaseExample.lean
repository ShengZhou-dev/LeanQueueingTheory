import LeanQueueingTheory.Queue.VacationFlow
import LeanQueueingTheory.Markov.FiniteExponentialKernel

/-! # Counterexample to phasewise duration-times-completion normalization

Capacity one, batches of one, and two alternating background phases. A 0-to-1
jump brings one customer. A 1-to-0 jump is silent. Each rate is one.
Setup, closing and service times are unit exponentials. The vacation has two
successive unit exponential phases. Entries of the eight-mode variable are
closing, first vacation stage empty/full, second vacation stage empty/full,
standby, setup, and service. Calendar time runs at proposal rate two.
-/
namespace LeanQueueingTheory.Queue.VacationPhaseExample
open Matrix VacationFlow
abbrev State := Fin 8 × Fin 2

def environment (s : State) : State :=
  if s.2=0 then (![7,2,2,4,4,6,6,7] s.1,1) else (s.1,0)

def timer (v : VacationFlow.Policy) (s : State) : State :=
  (![1,3,4,(if v=.single then 5 else 1),6,5,7,0] s.1,s.2)

def weight (v : VacationFlow.Policy) (s : State) : ℚ :=
  match v with
  | .single => !![380,308;267,154;89,178;172,77;176,263;249,77;288,400;452,616] s.1 s.2/4146
  | .multiple => !![1085,858;1200,572;400,800;743,286;781,1162;0,0;908,1035;1312,1716] s.1 s.2/12858

def proposal (v : VacationFlow.Policy) (s y : State) : ℚ :=
  ((if environment s=y then 1 else 0)+(if timer v s=y then 1 else 0))/2

-- Exact rational arithmetic for both finite chains.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem equilibrium (v : VacationFlow.Policy) :
    (∀ s, 0≤weight v s) ∧ ∑ s, weight v s = 1 ∧
      ∀ y, ∑ s, weight v s * proposal v s y = weight v y := by
  cases v <;> decide +kernel

noncomputable def phaseZero (v : VacationFlow.Policy) := ∑ s : Fin 8, weight v (s,0)

/-- The textbook row uses the correct closing and standby occupation, and
the unit-mean setup/service terms. Its vacation term is twice the exit
rate, hence twice the occupation of stage two. -/
def printed (v : VacationFlow.Policy) :=
  weight v (0,0)+weight v (5,0)+weight v (6,0)+weight v (7,0)+2*(weight v (3,0)+weight v (4,0))

theorem phase_normalization_fails (v : VacationFlow.Policy) :
    phaseZero v = 1/2 ∧ printed v = (if v=.single then 2065/4146 else 6353/12858) ∧
      printed v ≠ phaseZero v := by
  cases v <;> decide +kernel

end LeanQueueingTheory.Queue.VacationPhaseExample

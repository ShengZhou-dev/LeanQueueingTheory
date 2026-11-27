import LeanQueueingTheory.Markov.FiniteBalanceSolve
import LeanQueueingTheory.Markov.StationaryTests
import LeanQueueingTheory.Queue.StatisticalMultiplexer
import LeanQueueingTheory.Probability.Erlang

/-! # The finite MMPP/Eₙ/1 multiplexer

At most K customers fit, including the one in service. m is the total
number of exponential service stages left. A successful arrival adds n
stages. A service tick removes exactly one stage. This gives one state
per empty phase and n states per busy level without unreachable pairs.
-/
namespace LeanQueueingTheory.Queue.StatisticalMultiplexer
open Markov MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
abbrev PhaseState (K n : ℕ) := Bool × Fin (K*n+1)

structure Parameters where
  arrival : Bool → ℝ≥0
  switching : Bool → ℝ≥0
  service : ℝ≥0

namespace Parameters
variable (P : Parameters) {K n : ℕ}
def admits (x : PhaseState K n) := x.2.val+n≤K*n
instance (x : PhaseState K n) : Decidable (admits x) := Nat.decLe ..
def offered (x : PhaseState K n) : PhaseState K n :=
  if h : admits x then (x.1,⟨x.2.val+n,by unfold admits at h; omega⟩) else x
def serve (x : PhaseState K n) : PhaseState K n := (x.1,⟨x.2.val-1,(Nat.sub_le ..).trans_lt x.2.isLt⟩)
def step (x : PhaseState K n) : Fin 3 → PhaseState K n := ![( !x.1,x.2),offered x,serve x]
def rates (x : PhaseState K n) : Fin 3 → ℝ≥0 :=
  ![P.switching x.1,P.arrival x.1,if x.2.val=0 then 0 else P.service]
noncomputable def speed := 1+P.service+∑ i,(P.switching i+P.arrival i)
theorem speed_pos : 0<P.speed := by unfold speed; positivity

noncomputable def process (K n : ℕ) : BoundedEvents (PhaseState K n) (Fin 3) where
  rate := P.rates
  move := step
  speed := P.speed
  positive := P.speed_pos
  bound x := by
    rw [Fin.sum_univ_three]
    have b:=Finset.single_le_sum (f := fun i => P.switching i+P.arrival i) (fun _ _ => zero_le) (Finset.mem_univ x.1)
    have e : (if x.2.val=0 then 0 else P.service)≤P.service := by split <;> simp
    change P.switching x.1+P.arrival x.1+(if x.2.val=0 then 0 else P.service)≤1+P.service+_
    exact le_trans (add_le_add b e) (by rw [add_comm (∑ i,(P.switching i+P.arrival i)) P.service,add_assoc]; exact le_add_left le_rfl)

/-- Contributions of the environmental switch, proposed arrival and
individual service-stage completion, including rejected arrivals. -/
theorem generator (f : PhaseState K n → ℝ) (x : PhaseState K n) :
    (P.process K n).generator f x=(P.switching x.1:ℝ)*(f (!x.1,x.2)-f x)+
      (P.arrival x.1:ℝ)*(f (offered x)-f x)+(if x.2.val=0 then 0 else (P.service:ℝ))*(f (serve x)-f x) := by
  by_cases h : x.2=0 <;> simp [BoundedEvents.generator,process,Fin.sum_univ_three,rates,step,h]

theorem population_phase (x : PhaseState K n) (hn : 0<n) (busy : 0<x.2.val) :
    let q:=(x.2.val-1)/n
    let b:=(x.2.val-1)%n+1
    x.2.val=q*n+b ∧ 1≤b ∧ b≤n ∧ q<K := by
  have div:=Nat.mod_add_div (x.2.val-1) n
  have rm:=Nat.mod_lt (x.2.val-1) hn
  have small : x.2.val-1<K*n := by omega
  have qq := (Nat.div_lt_iff_lt_mul hn).mpr small
  dsimp only
  have reverse := Nat.mul_comm n ((x.2.val-1)/n)
  omega

end Parameters
end LeanQueueingTheory.Queue.StatisticalMultiplexer

import LeanQueueingTheory.Markov.LevelRate
import LeanQueueingTheory.Markov.InvariantAnchor

/-! # Boundary and interior balance rows of a finite-phase QBD -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.Green
open Matrix MarkedEpochs
open scoped ENNReal
variable {I J : Type*} [Fintype I] [Fintype J]
abbrev State (J I : Type*) := Sum J (ℕ × I)

structure Blocks (J I : Type*) where
  low : Mat J J
  enter : Mat J I
  leave : Mat I J
  up : Mat I I
  stay : Mat I I
  down : Mat I I

namespace Blocks
variable (Q : Blocks J I)

noncomputable def step : MarkedEpochs.Block (State J I)
  | .inl i,.inl j => Q.low i j
  | .inl i,.inr (n,j) => if n=0 then Q.enter i j else 0
  | .inr (n,i),.inl j => if n=0 then Q.leave i j else 0
  | .inr (m,i),.inr (n,j) => (if m+1=n then Q.up i j else 0)+(if m=n then Q.stay i j else 0)+
    (if m=n+1 then Q.down i j else 0)

def lowRow (p : Row (State J I)) : Mat Unit J:=fun _ j => p (.inl j)
def layer (p : Row (State J I)) (n : ℕ) : Mat Unit I:=fun _ i => p (.inr (n,i))

private theorem sum_if {X : Type*} [Fintype X] (p : Prop) [Decidable p] (f : X → ℝ≥0∞) :
    (∑ i,if p then f i else 0)=if p then ∑ i,f i else 0 := by by_cases h : p <;> simp [h]

theorem low_balance (p : Row (State J I)) :
    lowRow (act p Q.step)=lowRow p*Q.low+layer p 0*Q.leave := by
  ext i j
  change (∑' x,p x*Q.step x (.inl j))=_
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,ENNReal.tsum_prod']
  simp only [step,mul_ite,mul_zero,tsum_fintype]
  simp_rw [sum_if]
  rw [tsum_ite_eq 0]; rfl

theorem layer_balance (p : Row (State J I)) (n : ℕ) : layer (act p Q.step) n=
    inject (lowRow p*Q.enter) n+receive Q.up Q.stay Q.down (layer p) n := by
  ext i j
  change (∑' x,p x*Q.step x (.inr (n,j)))=_
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,ENNReal.tsum_prod']
  simp only [step,mul_add,mul_ite,mul_zero,tsum_fintype,Finset.sum_add_distrib]
  simp_rw [sum_if]
  rw [ENNReal.tsum_add,ENNReal.tsum_add,tsum_ite_eq n,tsum_ite_eq (n+1)]
  cases n with
  | zero => simp [receive,inject,Matrix.mul_apply,layer,lowRow]
  | succ n => simp [receive,inject,Matrix.mul_apply,layer]

end Blocks
end LeanQueueingTheory.Markov.QuasiBirthDeath.Green

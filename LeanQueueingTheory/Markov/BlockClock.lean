import LeanQueueingTheory.Markov.LevelCoordinates
import LeanQueueingTheory.Markov.LevelCalendar

/-! # Constructing the continuous-time QBD from six physical clock blocks

All six blocks are nonnegative intensities on a common Poisson clock.
The diagonal of the stay block includes unused clock ticks. At the first
homogeneous layer the down block is replaced by the rectangular leave
block. -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
structure BlockClock (J I : Type*) [Fintype J] [Fintype I] where
  speed : ℝ≥0
  positive : 0<speed
  low : Matrix J J ℝ≥0
  enter : Matrix J I ℝ≥0
  leave : Matrix I J ℝ≥0
  up : Matrix I I ℝ≥0
  stay : Matrix I I ℝ≥0
  down : Matrix I I ℝ≥0
  low_sum : ∀ j,(∑ k,low j k)+(∑ k,enter j k)=speed
  tail_sum : ∀ i,(∑ k,up i k)+(∑ k,stay i k)+(∑ k,down i k)=speed
  leave_sum : ∀ i,(∑ k,leave i k)=∑ k,down i k

namespace BlockClock
variable {J I : Type*} [Fintype J] [Fintype I] (B : BlockClock J I)
abbrev Label (J I : Type*) := J ⊕ (Fin 3 × I)
noncomputable def bulk (i : I) (a : Fin 3) : I → ℝ≥0 := ![B.up i,B.stay i,B.down i] a

noncomputable def intensity : StripState J I → Label J I → ℝ≥0
  | .inl i,.inl j => B.low i j
  | .inl i,.inr (a,j) => if a=0 then B.enter i j else 0
  | .inr (0,i),.inl j => B.leave i j
  | .inr (_+1,_),.inl _ => 0
  | .inr (0,i),.inr (a,j) => if a=2 then 0 else B.bulk i a j
  | .inr (_+1,i),.inr (a,j) => B.bulk i a j

def target : StripState J I → Label J I → StripState J I
  | .inl _,.inl j => .inl j
  | .inl _,.inr (_,j) => .inr (0,j)
  | .inr (0,_),.inl j => .inl j
  | .inr (n+1,i),.inl _ => .inr (n+1,i)
  | .inr (n,_),.inr (a,j) => .inr (![n+1,n,n-1] a,j)

theorem total (x : StripState J I) : ∑ l,B.intensity x l=B.speed := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_three]
  rcases x with j|⟨n,i⟩
  · simpa [intensity] using B.low_sum j
  · cases n with
    | zero =>
      simp [intensity,bulk,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide]
      rw [B.leave_sum]; simpa only [add_comm,add_left_comm,add_assoc] using B.tail_sum i
    | succ n => simpa [intensity,bulk] using B.tail_sum i

noncomputable def events : BoundedEvents (StripState J I) (Label J I) where
  rate := B.intensity
  move := target
  speed := B.speed
  positive := B.positive
  bound x := (B.total x).le

def changeLevel (l : Label J I) : ℤ := l.elim (fun _ => 0) (fun a => ![1,0,-1] a.1)
def nextPhase (i : I) (l : Label J I) := l.elim (fun _ => i) Prod.snd
noncomputable def strip : Strip J I (Label J I) where
  events := B.events
  mark i l := B.intensity (.inr (1,i)) l/B.speed
  total i := by rw [←Finset.sum_div,B.total,div_self B.positive.ne']
  dest := nextPhase
  delta _ := changeLevel
  skip i l := by rcases l with j|⟨a,k⟩
                 · change -1≤(0:ℤ) ∧ (0:ℤ)≤1; decide
                 · fin_cases a <;> norm_num [changeLevel]
  rate n i l := by
    rw [show B.events.speed=B.speed from rfl,mul_comm,div_mul_cancel₀ _ B.positive.ne']
    cases l <;> rfl
  move n i l := by
    rcases l with j|⟨a,k⟩
    · exact ⟨n+1,rfl,by change (_:ℤ)-_=0; exact sub_self _⟩
    · fin_cases a
      · exact ⟨n+2,rfl,by change (_:ℤ)-_=1; push_cast; ring⟩
      · exact ⟨n+1,rfl,by change (_:ℤ)-_=0; exact sub_self _⟩
      · exact ⟨n,rfl,by change (_:ℤ)-_= -1; push_cast; ring⟩

end BlockClock
end LeanQueueingTheory.Markov.QuasiBirthDeath

import LeanQueueingTheory.Markov.LevelDrift
import LeanQueueingTheory.Markov.StationarySubharmonic

/-! # Uniformized homogeneous QBD above an arbitrary finite boundary -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath
open Matrix
open scoped NNReal
abbrev StripState (J I : Type*) := Sum J (ℕ × I)

/-- Low levels with arbitrary phase counts are collected into J. Tail
level n+1 has phases I. Each clock mark has level change -1, 0 or 1.
Virtual self transitions may be included in the event labels. -/
structure Strip (J I L : Type*) [Fintype L] where
  events : BoundedEvents (StripState J I) L
  mark : I → L → ℝ≥0
  total : ∀ i,∑ l,mark i l=1
  dest : I → L → I
  delta : I → L → ℤ
  skip : ∀ i l,-1≤delta i l ∧ delta i l≤1
  rate : ∀ n i l,events.rate (.inr (n+1,i)) l=events.speed*mark i l
  move : ∀ n i l,∃ m,events.move (.inr (n+1,i)) l=.inr (m,dest i l) ∧
    (m:ℤ)-(n+1:ℕ)=delta i l

namespace Strip
variable {J I L : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype L] (Q : Strip J I L)

noncomputable def background : Matrix I I ℝ:=fun i j => ∑ l,if Q.dest i l=j then (Q.mark i l:ℝ) else 0
noncomputable def drift (i : I):=∑ l,(Q.mark i l:ℝ)*(Q.delta i l:ℝ)

omit [Fintype I] [Nonempty I] in
theorem background_nonneg (i j : I) : 0≤Q.background i j :=
  Finset.sum_nonneg fun l _ => by split <;> positivity

omit [Nonempty I] in
theorem background_action (x : I → ℝ) (i : I) : (Q.background *ᵥ x) i=∑ l,(Q.mark i l:ℝ)*x (Q.dest i l) := by
  classical
  simp only [background,mulVec,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro l _
  simp [ite_mul,Finset.sum_ite_eq]

omit [Nonempty I] in
theorem background_rows (i : I) : ∑ j,Q.background i j=1 := by
  have x:=Q.background_action (fun _ => 1) i
  simpa [mulVec,dotProduct,←NNReal.coe_sum,Q.total] using x

omit [Fintype I] [Nonempty I] in
theorem phase_edge (i : I) (l : L) (h : 0<Q.mark i l) : 0<Q.background i (Q.dest i l) := by
  apply lt_of_lt_of_le (NNReal.coe_pos.mpr h)
  unfold background
  exact (if_pos rfl).symm.le.trans (Finset.single_le_sum
    (f := fun k => if Q.dest i k=Q.dest i l then (Q.mark i k:ℝ) else 0)
    (fun k _ => by split <;> positivity) (Finset.mem_univ l))

omit [Nonempty I] in
theorem background_increment (g : I → ℝ) (i : I) :
    (Q.background *ᵥ g) i-g i=∑ l,(Q.mark i l:ℝ)*(g (Q.dest i l)-g i) := by
  have z : ∑ l,(Q.mark i l:ℝ)=1 := by exact_mod_cast Q.total i
  rw [Q.background_action]; simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,z,one_mul]

def phaseConnected := ∀ i j,Relation.ReflTransGen (fun i j => 0<Q.background i j) i j

noncomputable def shift (g : I → ℝ) (i : I) (l : L) := (Q.delta i l:ℝ)+g (Q.dest i l)-g i

omit [Nonempty I] in
theorem corrected_of_harmonic (π : I → ℝ) (unit : ∑ i,π i=1) (stat : π ᵥ* Q.background=π)
    (harmonic : ∀ x : I → ℝ,Q.background *ᵥ x=x → ∃ c,∀ i,x i=c) :
    ∃ g : I → ℝ,∀ i,(∑ l,(Q.mark i l:ℝ)*Q.shift g i l)=π ⬝ᵥ Q.drift := by
  obtain ⟨g,eq⟩:=corrector_of_harmonic Q.background harmonic π Q.drift unit stat
  refine ⟨g,fun i => ?_⟩
  have h : ∑ l,(Q.mark i l:ℝ)=1 := by exact_mod_cast Q.total i
  rw [←eq i,Q.background_action]
  simp only [shift,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,h,one_mul,drift]

theorem corrected (π : I → ℝ) (unit : ∑ i,π i=1) (stat : π ᵥ* Q.background=π) (conn : Q.phaseConnected) :
    ∃ g : I → ℝ,∀ i,(∑ l,(Q.mark i l:ℝ)*Q.shift g i l)=π ⬝ᵥ Q.drift :=
  Q.corrected_of_harmonic π unit stat (harmonic_constant Q.background Q.background_nonneg Q.background_rows conn)

noncomputable def height (g : I → ℝ) : StripState J I → ℝ
  | .inl _ => 0
  | .inr (n,i) => (n:ℝ)+g i

omit [DecidableEq I] [Fintype I] [Nonempty I] in
theorem height_step (g : I → ℝ) (n : ℕ) (i : I) (l : L) :
    height g (Q.events.move (.inr (n+1,i)) l)-height g (.inr (n+1,i):StripState J I)=Q.shift g i l := by
  obtain ⟨m,h,e⟩:=Q.move n i l
  rw [h]; simp only [height,shift,Nat.cast_add,Nat.cast_one]
  have re : (m:ℝ)-((n:ℝ)+1)=(Q.delta i l:ℝ) := by exact_mod_cast e
  linarith

end Strip
end LeanQueueingTheory.Markov.QuasiBirthDeath

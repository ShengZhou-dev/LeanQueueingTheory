import LeanQueueingTheory.Markov.LevelCriterion

/-! # Finite boundary coordinates and a uniformized physical level process -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath
open scoped NNReal ENNReal
variable {I L : Type*} [Fintype L]

instance sumSingleton {B A : Type*} [MeasurableSpace B] [MeasurableSpace A]
    [MeasurableSingletonClass B] [MeasurableSingletonClass A] :
    MeasurableSingletonClass (B ⊕ A) where
  measurableSet_singleton x := by
    rcases x with b|a
    · simpa only [Set.image_singleton] using (measurableSet_singleton b).inl_image (β := A)
    · simpa only [Set.image_singleton] using (measurableSet_singleton a).inr_image (α := B)

def coordinates (s : ℕ) (I : Type*) : StripState (Fin s × I) I ≃ ℕ × I where
  toFun := Sum.elim (fun x => (x.1.val,x.2)) (fun x => (s+x.1,x.2))
  invFun x := if h : x.1<s then .inl (⟨x.1,h⟩,x.2) else .inr (x.1-s,x.2)
  left_inv x := by rcases x with ⟨i,j⟩|⟨i,j⟩ <;> simp
  right_inv x := by rcases x with ⟨n,i⟩; by_cases h : n<s
                    · simp [h]
                    · simp [h,Nat.add_sub_of_le (Nat.le_of_not_gt h)]

/-- Uniformization includes the unused part of the dominating clock as
an explicit idle label. This permits model builders to provide physical
jump rates directly without adding artificial level changes. -/
noncomputable def coordinateEvents (J : BoundedEvents (ℕ × I) L) (s : ℕ) :
    BoundedEvents (StripState (Fin s × I) I) (Option L) where
  rate x := J.intensity (coordinates s I x)
  move x l := (coordinates s I).symm (J.target (coordinates s I x) l)
  speed := J.speed
  positive := J.positive
  bound _ :=  (J.total _).le

theorem coordinate_generator (J : BoundedEvents (ℕ × I) L) (s : ℕ) (f : ℕ × I → ℝ)
    (x : StripState (Fin s × I) I) :
    (coordinateEvents J s).generator (f ∘ coordinates s I) x=J.generator f (coordinates s I x) := by
  simp only [BoundedEvents.generator,coordinateEvents,Function.comp_apply,Equiv.apply_symm_apply,Fintype.sum_option,
    BoundedEvents.target,BoundedEvents.intensity,sub_self,mul_zero,zero_add]

theorem coordinate_path {s : ℕ} (J : BoundedEvents (ℕ × I) L) {u v : ℕ × I} (path : J.Reaches u v) :
    (coordinateEvents J s).Reaches ((coordinates s I).symm u) ((coordinates s I).symm v) := by
  let e:=coordinates s I
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨l,hl,rfl⟩:=step
    apply ih.tail
    refine ⟨some l,?_,?_⟩
    · change 0<J.rate (e (e.symm _)) l; rwa [e.apply_symm_apply]
    · change e.symm (J.move (e (e.symm _)) l)=_; rw [e.apply_symm_apply]

theorem coordinate_reach {s : ℕ}
    (J : BoundedEvents (ℕ × I) L) (reach : J.Communicates) : (coordinateEvents J s).Communicates := by
  intro x y
  let e:=coordinates s I
  simpa only [e,Equiv.symm_apply_apply] using coordinate_path (s := s) J (reach (e x) (e y))

/-- Specify the internal state updates at levels above the finite boundary.
The coordinates give all boundary transitions directly from the input model. -/
noncomputable def naturalStrip (J : BoundedEvents (ℕ × I) L) (s : ℕ)
    (rate : I → L → ℝ≥0) (dest : I → L → I) (delta : I → L → ℤ)
    (skip : ∀ i l,-1≤delta i l ∧ delta i l≤1)
    (rates : ∀ n i l,J.rate (s+(n+1),i) l=rate i l)
    (moves : ∀ n i l,∃ m,J.move (s+(n+1),i) l=(s+m,dest i l) ∧ (m:ℤ)-(n+1:ℕ)=delta i l) :
    Strip (Fin s × I) I (Option L) where
  events := coordinateEvents J s
  mark i l := J.intensity (s+1,i) l/J.speed
  total i := by rw [←Finset.sum_div,J.total,div_self J.positive.ne']
  dest i := Option.elim' i (dest i)
  delta i := Option.elim' 0 (delta i)
  skip i l := by cases l with | none => norm_num | some l => exact skip i l
  rate n i l := by
    change J.intensity (s+(n+1),i) l=J.speed*(J.intensity (s+1,i) l/J.speed)
    rw [mul_comm J.speed,div_mul_cancel₀ _ J.positive.ne']
    cases l with
    | none => simp only [BoundedEvents.intensity,BoundedEvents.idle,rates,show s+1=s+(0+1) from rfl]
    | some l => exact (rates n i l).trans (rates 0 i l).symm
  move n i l := by
    cases l with
    | none => exact ⟨n+1,(coordinates s I).symm_apply_apply _,by simp⟩
    | some l =>
      obtain ⟨m,e,h⟩:=moves n i l
      refine ⟨m,?_,h⟩
      apply (coordinates s I).injective
      exact ((coordinates s I).apply_symm_apply _).trans e

end LeanQueueingTheory.Markov.QuasiBirthDeath

import LeanQueueingTheory.Markov.BlockClock
import LeanQueueingTheory.Markov.CycleRewards

/-! # Identifying the six blocks with actual one-tick and calendar probabilities -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.BlockClock
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
variable {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I] (B : BlockClock J I)

noncomputable def prob {A C : Type*} (M : Matrix A C ℝ≥0) : Green.Mat A C :=
  fun i j => ((M i j/B.speed : ℝ≥0):ℝ≥0∞)
noncomputable def blocks : Green.Blocks J I :=
  ⟨B.prob B.low,B.prob B.enter,B.prob B.leave,B.prob B.up,B.prob B.stay,B.prob B.down⟩

variable [MeasurableSpace (StripState J I)] [MeasurableSingletonClass (StripState J I)]
theorem row (x y : StripState J I) : B.events.kernel x {y}=
    ∑ l,if target x l=y then ((B.intensity x l/B.speed:ℝ≥0):ℝ≥0∞) else 0 := by
  have v0:=(ENNReal.coe_ne_zero.mpr B.positive.ne')
  apply (ENNReal.mul_left_inj v0 ENNReal.coe_ne_top).mp
  change B.events.kernel x {y}*(B.events.speed:ℝ≥0∞)=_
  rw [B.events.scaled_row,Finset.sum_mul]
  have idle : B.events.idle x=0:=tsub_eq_zero_of_le (B.total x).ge
  simp only [idle,ENNReal.coe_zero,ite_self,add_zero,ite_mul,zero_mul,←ENNReal.coe_mul,
    div_mul_cancel₀ _ B.positive.ne']
  apply Finset.sum_congr rfl; intro l _; by_cases h : target x l=y <;> simp [events,h]

private theorem choose_level (a b : ℕ) (j : I) (f : I → ℝ≥0∞) :
    (∑ k,if a=b ∧ k=j then f k else 0)=if a=b then f j else 0 := by
  by_cases h : a=b <;> simp [h]

theorem atoms (x y : StripState J I) : B.events.kernel x {y}=B.blocks.step x y := by
  rw [B.row,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_three]
  rcases x with i|⟨m,i⟩ <;> rcases y with j|⟨n,j⟩
  · simp [target,intensity,blocks,Green.Blocks.step,prob]
  · cases n <;> simp [target,intensity,blocks,Green.Blocks.step,prob,show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide]
  · cases m <;> simp [target,intensity,blocks,Green.Blocks.step,prob]
  · cases m with
    | zero =>
      cases n with
      | zero => simp [target,intensity,blocks,Green.Blocks.step,prob,bulk,show (1:Fin 3)≠2 by decide]
      | succ n =>
        cases n <;> simp [target,intensity,blocks,Green.Blocks.step,prob,bulk,show (0:Fin 3)≠2 by decide]
    | succ k =>
      simp only [target,intensity,bulk,blocks,Green.Blocks.step,prob,Sum.inr.injEq,Prod.mk.injEq,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Nat.add_one_sub_one,
        zero_div,ENNReal.coe_zero,ite_self,Finset.sum_const_zero,zero_add,choose_level]
      simp [eq_comm]

theorem calendar (μ : Measure (StripState J I)) [IsProbabilityMeasure μ]
    (steady : ∀ t,(Uniformization.transition B.events.kernel B.speed t).Invariant μ)
    (o : J) (conn : B.events.Communicates) :
    let p:=μ.toPMF
    let C:=B.blocks
    let R:=Green.rate C.up C.stay C.down
    (∀ n,Green.real (Green.Blocks.layer p n)=Green.real (Green.Blocks.layer p 0)*(Green.real R)^n) ∧
    Green.Blocks.lowRow p=Green.Blocks.lowRow p*C.low+Green.Blocks.layer p 0*C.leave ∧
    Green.Blocks.layer p 0=Green.Blocks.lowRow p*C.enter+Green.Blocks.layer p 0*C.stay+Green.Blocks.layer p 1*C.down ∧
    (∑ j : J,μ.real {.inl j})+(∑ j : I,(Green.real (Green.Blocks.layer p 0)*(1-Green.real R)⁻¹) () j)=1 := by
  apply B.blocks.calendar_law B.events.kernel B.positive B.atoms μ steady o
  · intro x; simp_rw [←B.atoms]; exact B.events.clock_path (conn x _)
  · exact fun i => B.events.positive_atoms conn μ ((Uniformization.invariant_iff _ B.positive μ).mp steady) _

end LeanQueueingTheory.Markov.QuasiBirthDeath.BlockClock

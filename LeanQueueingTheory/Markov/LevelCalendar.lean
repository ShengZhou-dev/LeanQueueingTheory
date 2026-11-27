import LeanQueueingTheory.Markov.LevelResolvent
import LeanQueueingTheory.Markov.UniformizedGenerator

/-! # Matrix-geometric probabilities at calendar time and boundary equations -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.Green.Blocks
open Matrix MarkedEpochs MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [MeasurableSpace (State J I)] [MeasurableSingletonClass (State J I)] (Q : Blocks J I)

theorem calendar_law (K : Kernel (State J I) (State J I)) [IsMarkovKernel K] {v : ℝ≥0} (hv : 0<v)
    (clock : ∀ x y,K x {y}=Q.step x y) (μ : Measure (State J I)) [IsProbabilityMeasure μ]
    (steady : ∀ t,(Uniformization.transition K v t).Invariant μ) (o : J)
    (reach : ∀ x,Relation.ReflTransGen (fun i j => 0<Q.step i j) x (.inl o))
    (pos : ∀ i,0<μ {Sum.inr (0,i)}) :
    let p:=μ.toPMF
    let R:=rate Q.up Q.stay Q.down
    (∀ n,real (layer p n)=real (layer p 0)*(real R)^n) ∧
    lowRow p=lowRow p*Q.low+layer p 0*Q.leave ∧
    layer p 0=lowRow p*Q.enter+layer p 0*Q.stay+layer p 1*Q.down ∧
    (∑ j : J,μ.real {.inl j})+(∑ j : I,(real (layer p 0)*(1-real R)⁻¹) () j)=1 := by
  dsimp only
  have inv:=(Uniformization.invariant_iff K hv μ).mp steady
  have bal : act μ.toPMF Q.step=μ.toPMF := by
    funext y
    have e:=congrArg (fun m : Measure (State J I) => m {y}) inv
    change (K ∘ₘ μ) {y}=μ {y} at e
    rw [Measure.bind_apply (measurableSet_singleton _) K.aemeasurable,lintegral_countable'] at e
    simpa only [act,Measure.toPMF_apply,←clock,mul_comm] using e
  have rows (x : State J I) : ∑' y,Q.step x y=1 := by
    simp_rw [←clock]; exact (K x).toPMF.tsum_coe
  have geo:=Q.stationary_layers μ.toPMF bal rows o reach
  have pp (i : I) : 0<μ.toPMF (.inr (0,i)):=pos i
  have f (n : ℕ) (i j : I) : (rate Q.up Q.stay Q.down^n) i j≠⊤ :=
    ((ENNReal.le_tsum n).trans_lt (finite_series pp geo i j).lt_top).ne
  refine ⟨fun n => ?_,?_,?_,normalization pp geo⟩
  · rw [geo n,real_mul (layer μ.toPMF 0) _ (fun _ j => (μ.toPMF.apply_lt_top _).ne) (f n),real_power _ f]
  · simpa only [bal] using Q.low_balance μ.toPMF
  · simpa only [bal,inject,receive,add_assoc] using Q.layer_balance μ.toPMF 0

/-- Printed (7.3.16) sets C₁=R at s=1. In the ordinary M/M/1 example
the loss of level-zero probability is exactly balanced by the first
positive level, for which the multiplier relative to itself is one. -/
theorem first_boundary_counterexample :
    let p₀ : ℝ:=1/2
    let p₁ : ℝ:=1/4
    let R : ℝ:=1/2
    (-p₀+2*p₁)=0 ∧ p₁*(-2+2*R)≠0 ∧ p₁*(-2+2*1)=0 := by norm_num

/-- In the M/E₂/1 example the up block from empty has only one nonzero
column. The proposed matrix equation C₀B₀+A+RD=0 cannot hold in the
second column, although multiplication by the actual row gives balance. -/
theorem rectangular_boundary_counterexample (c : Fin 2 → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    let B₀ : Matrix Unit (Fin 2) ℝ:=fun _ j => if j=0 then 1 else 0
    let C₀ : Matrix (Fin 2) Unit ℝ:=fun i _ => c i
    let A : Matrix (Fin 2) (Fin 2) ℝ:=!![-2,1;0,-2]
    let D : Matrix (Fin 2) (Fin 2) ℝ:=!![0,0;1,0]
    C₀*B₀+A+R*D≠0 := by
  dsimp only
  intro h
  have e:=congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [Matrix.mul_apply,Fin.sum_univ_two] at e
  change (∑ _ : Unit,c 0*(if (1:Fin 2)=0 then (1:ℝ) else 0))+1=0 at e
  norm_num at e

end LeanQueueingTheory.Markov.QuasiBirthDeath.Green.Blocks

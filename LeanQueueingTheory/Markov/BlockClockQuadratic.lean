import LeanQueueingTheory.Markov.BlockClockSeries
import LeanQueueingTheory.Markov.LevelQuadratic

/-! # The physical generator quadratic of a uniformized level clock -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.BlockClock
open Matrix
open scoped NNReal ENNReal Green
variable {J I : Type*} [Fintype J] [Fintype I] [DecidableEq I] (B : BlockClock J I)
noncomputable def intensityMatrix (M : Matrix I I ℝ≥0) : Matrix I I ℝ := fun i j => M i j
noncomputable def holding := intensityMatrix B.stay-(B.speed:ℝ) • (1 : Matrix I I ℝ)

omit [DecidableEq I] in
private theorem scaled_block (M : Matrix I I ℝ≥0) : Green.real (B.prob M)=(B.speed:ℝ)⁻¹ • intensityMatrix M := by
  ext i j; change ((M i j/B.speed:ℝ≥0):ℝ≥0∞).toReal=_
  rw [ENNReal.coe_toReal,NNReal.coe_div,div_eq_inv_mul]; rfl

theorem fixed_iff (R : Matrix I I ℝ) :
    R=Green.real B.blocks.up+R*Green.real B.blocks.stay+R^2*Green.real B.blocks.down ↔
      R^2*intensityMatrix B.down+R*B.holding+intensityMatrix B.up=0 := by
  change R=Green.real (B.prob B.up)+R*Green.real (B.prob B.stay)+R^2*Green.real (B.prob B.down) ↔ _
  simp only [scaled_block]
  apply Iff.trans _ (Green.generator_quadratic R B.holding (intensityMatrix B.up) (intensityMatrix B.down)
    (NNReal.coe_pos.mpr B.positive))
  simp only [holding,smul_sub,smul_smul,inv_mul_cancel₀ (NNReal.coe_pos.mpr B.positive).ne',one_smul,
    add_sub_cancel]

theorem least_generator (fin : Green.Finite (Green.rate B.blocks.up B.blocks.stay B.blocks.down)) :
    let U:=intensityMatrix B.up
    let D:=intensityMatrix B.down
    B.rateMatrix^2*D+B.rateMatrix*B.holding+U=0 ∧
      ∀ X : Matrix I I ℝ,Green.Positive X → X^2*D+X*B.holding+U=0 → ∀ i j,B.rateMatrix i j≤X i j := by
  have h:=Green.least_real B.blocks.up B.blocks.stay B.blocks.down (fun _ _ => ENNReal.coe_ne_top)
    (fun _ _ => ENNReal.coe_ne_top) (fun _ _ => ENNReal.coe_ne_top) fin
  exact ⟨(B.fixed_iff _).mp h.1,fun X hp eq => h.2 X hp ((B.fixed_iff X).mpr eq)⟩

theorem finite_of_solution (X : Matrix I I ℝ) (x : Green.Positive X)
    (eq : X^2*intensityMatrix B.down+X*B.holding+intensityMatrix B.up=0) :
    Green.Finite (Green.rate B.blocks.up B.blocks.stay B.blocks.down) := by
  have p {M : Green.Mat I I} : Green.Positive (Green.real M) := fun _ _ => ENNReal.toReal_nonneg
  have mult {M N : Matrix I I ℝ} (m : Green.Positive M) (n : Green.Positive N) : Green.Positive (M*N) :=
    fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (m _ k) (n k _)
  have plus {M N : Matrix I I ℝ} (m : Green.Positive M) (n : Green.Positive N) : Green.Positive (M+N) :=
    fun i j => add_nonneg (m i j) (n i j)
  have lr (M : Matrix I I ℝ≥0) : Green.lift (Green.real (B.prob M))=B.prob M :=
    Matrix.ext fun i j => ENNReal.ofReal_toReal ENNReal.coe_ne_top
  have fx:=congrArg Green.lift ((B.fixed_iff X).mpr eq)
  change Green.lift X=Green.lift (Green.real (B.prob B.up)+X*Green.real (B.prob B.stay)+X^2*Green.real (B.prob B.down)) at fx
  rw [pow_two,Green.lift_add (plus p (mult x p)) (mult (mult x x) p),
    Green.lift_add p (mult x p),Green.lift_mul x p,Green.lift_mul (mult x x) p,Green.lift_mul x x,lr,lr,lr,←pow_two] at fx
  have le:=Green.rate_least B.blocks.up B.blocks.stay B.blocks.down (Green.lift X) fx.ge
  exact fun i j => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le i j)

end LeanQueueingTheory.Markov.QuasiBirthDeath.BlockClock

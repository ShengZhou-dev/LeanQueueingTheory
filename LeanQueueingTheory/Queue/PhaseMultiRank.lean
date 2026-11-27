import LeanQueueingTheory.Queue.PhaseMultiRoot
import LeanQueueingTheory.Queue.PhaseMultiBlocks
import LeanQueueingTheory.Markov.BlockClockQuadratic

/-! # Rank-one structure of the minimal PH/M/s rate matrix -/
namespace LeanQueueingTheory.Queue.PhaseMulti
open Matrix Markov Markov.PhaseType Markov.QuasiBirthDeath PhaseClock
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (T : Representation I) (b : ℕ) (r : ℝ≥0)

theorem blocks_eq : let B:=blocks T b r
    BlockClock.intensityMatrix B.up=vecMulVec T.exitRate (MPH1.beta T) ∧
    B.holding=T.generator-(service b r:ℝ) • 1 ∧
    BlockClock.intensityMatrix B.down=(service b r:ℝ) • 1 := by
  refine ⟨rfl,?_,?_⟩
  · ext i j
    change (silent T i j:ℝ)-((speed T+service b r:ℝ≥0):ℝ)*(1:Matrix I I ℝ) i j=_
    rw [silent_real,NNReal.coe_add]
    by_cases e:i=j <;> simp [Matrix.one_apply,e]
  · ext i j; by_cases e:i=j <;> simp [BlockClock.intensityMatrix,blocks,e]

theorem rank_one : ∃ v : I → ℝ,(∀ j,0≤v j) ∧ (blocks T b r).rateMatrix=vecMulVec T.exitRate v := by
  let B:=blocks T b r
  let H:=Green.potential B.blocks.up B.blocks.stay B.blocks.down (1:Green.Mat I I) 0
  let w : I → ℝ≥0∞:=fun j => ∑ k,((T.initial k/B.speed:ℝ≥0):ℝ≥0∞)*H k j
  refine ⟨fun j => (w j).toReal,fun _ => ENNReal.toReal_nonneg,?_⟩
  ext i j
  have term (k) : B.blocks.up i k=(exit T i:ℝ≥0∞)*((T.initial k/B.speed:ℝ≥0):ℝ≥0∞) := by
    change (((exit T i*T.initial k)/B.speed:ℝ≥0):ℝ≥0∞)=_
    rw [mul_div_assoc,ENNReal.coe_mul]
  change (∑ k,B.blocks.up i k*H k j).toReal=T.exitRate i*(w j).toReal
  simp only [term,mul_assoc,←Finset.mul_sum,ENNReal.toReal_mul,ENNReal.coe_toReal]
  rfl

theorem exit_positive : ∃ i,0<T.exitRate i := by
  have h:=MPH1.transform_positive T 0
  by_contra! all
  have z : T.exitRate=0:=funext (fun i => le_antisymm (all i) (T.exitRate_nonneg i))
  simp [z] at h

noncomputable def candidate (g : ℝ≥0) (z : ℝ) : Matrix I I ℝ :=
  vecMulVec T.exitRate (MPH1.beta T ᵥ* T.resolvent (discount g z))

theorem candidate_nonneg (g : ℝ≥0) (z : ℝ) : Green.Positive (candidate T g z) := fun i j =>
  mul_nonneg (T.exitRate_nonneg i) (Finset.sum_nonneg fun k _ => mul_nonneg (T.initial k).coe_nonneg (T.resolvent_nonneg _ k j))

theorem quadratic_row (g : ℝ≥0) (v : I → ℝ) :
    let R:=vecMulVec T.exitRate v
    R^2*((g:ℝ) • 1)+R*(T.generator-(g:ℝ) • 1)+vecMulVec T.exitRate (MPH1.beta T)=0 ↔
    v ᵥ* (((g:ℝ)*(1-v ⬝ᵥ T.exitRate)) • 1-T.generator)=MPH1.beta T := by
  dsimp only
  rw [Matrix.mul_smul,mul_one,pow_two,vecMulVec_mul_vecMulVec,←vecMulVec_smul,vecMulVec_mul,
    ←Matrix.vecMulVec_add,←Matrix.vecMulVec_add,Matrix.vecMulVec_eq_zero]
  obtain ⟨i,hi⟩:=exit_positive T
  have nz : T.exitRate≠0 := by intro h; exact hi.ne' (congrFun h i)
  simp only [nz,false_or,vecMul_sub,vecMul_smul,vecMul_one,funext_iff]
  constructor <;> intro h j <;> have e:=h j <;>
    simp only [Pi.add_apply,Pi.zero_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at e ⊢ <;> linarith only [e]

theorem candidate_equation (g : ℝ≥0) {z : ℝ} (hz : z≤1) (fix : transform T g z=z) :
    let R:=candidate T g z
    R^2*((g:ℝ) • 1)+R*(T.generator-(g:ℝ) • 1)+vecMulVec T.exitRate (MPH1.beta T)=0 := by
  apply (quadratic_row T g _).mpr
  rw [←dotProduct_mulVec,show MPH1.beta T ⬝ᵥ (T.resolvent (discount g z) *ᵥ T.exitRate)=z from fix,vecMul_vecMul]
  have eq : ((g:ℝ)*(1-z)) • (1 : Matrix I I ℝ)-T.generator= -(shifted T.generator (discount g z)) := by
    simp [shifted,discount,Real.coe_toNNReal _ (sub_nonneg.mpr hz)]
  rw [eq,Representation.resolvent,nonsing_inv_mul _ ((-(shifted T.generator (discount g z))).isUnit_iff_isUnit_det.mp
    (T.resolvent_unit (discount g z).coe_nonneg)),vecMul_one]

end LeanQueueingTheory.Queue.PhaseMulti

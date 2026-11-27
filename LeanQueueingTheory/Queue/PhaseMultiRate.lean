import LeanQueueingTheory.Queue.PhaseMultiRank

/-! # Identifying the least PH/M/s rate matrix with the subunit-root formula -/
namespace LeanQueueingTheory.Queue.PhaseMulti
open Matrix Markov Markov.PhaseType Markov.QuasiBirthDeath PhaseClock Set
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (T : Representation I) (b : ℕ) (r : ℝ≥0)

theorem rate_formula (load : frequency T<service b r) :
    let g:=service b r
    ∃ z : ℝ,z∈Ioo 0 1 ∧ transform T g z=z ∧ (∀ y,y∈Ioo 0 1 → transform T g y=y → y=z) ∧
      (blocks T b r).rateMatrix=candidate T g z := by
  let B:=blocks T b r
  let g:=service b r
  obtain ⟨z,⟨hz,fix⟩,unique⟩:=unique_root T g load
  obtain ⟨up,stay,down⟩:=blocks_eq T b r
  have eq : (candidate T g z)^2*BlockClock.intensityMatrix B.down+candidate T g z*B.holding+BlockClock.intensityMatrix B.up=0 := by
    rw [up,stay,down]; exact candidate_equation T g hz.2.le fix
  have nn:=candidate_nonneg T g z
  have least:=B.least_generator (B.finite_of_solution _ nn eq)
  have le:=least.2 _ nn eq
  obtain ⟨v,_,rank⟩:=rank_one T b r
  obtain ⟨i,pos⟩:=exit_positive T
  let w:=MPH1.beta T ᵥ* T.resolvent (discount g z)
  have cmp (j : I) : v j≤w j := by
    have h:=le i j; change (blocks T b r).rateMatrix i j≤_ at h
    rw [rank] at h; exact (mul_le_mul_iff_right₀ pos).mp h
  let x:=v ⬝ᵥ T.exitRate
  have xu : x≤z := by
    have ew : w ⬝ᵥ T.exitRate=z:=by rw [←fix]; exact (dotProduct_mulVec ..).symm
    rw [←ew]; exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (cmp j) (T.exitRate_nonneg j)
  have q:=least.1
  change (blocks T b r).rateMatrix^2*BlockClock.intensityMatrix B.down+(blocks T b r).rateMatrix*B.holding+
    BlockClock.intensityMatrix B.up=0 at q
  rw [rank,down,stay,up] at q
  have row:=(quadratic_row T g v).mp q
  have factor : (((g:ℝ)*(1-x)) • (1 : Matrix I I ℝ)-T.generator)= -(shifted T.generator (discount g x)) := by
    simp [shifted,discount,Real.coe_toNNReal _ (sub_nonneg.mpr (xu.trans hz.2.le))]
  change v ᵥ* (((g:ℝ)*(1-x)) • 1-T.generator)=_ at row
  rw [factor] at row
  have rv:=congrArg (· ᵥ* T.resolvent (discount g x)) row
  rw [vecMul_vecMul,show -(shifted T.generator (discount g x))*T.resolvent (discount g x)=1 from
    mul_nonsing_inv _ ((-(shifted T.generator (discount g x))).isUnit_iff_isUnit_det.mp
      (T.resolvent_unit (discount g x).coe_nonneg)),vecMul_one] at rv
  have fx : transform T g x=x := (dotProduct_mulVec ..).trans (congrArg (· ⬝ᵥ T.exitRate) rv.symm)
  have positive : 0<x:=fx ▸ MPH1.transform_positive T (discount g x)
  have xz:=unique x ⟨⟨positive,xu.trans_lt hz.2⟩,fx⟩
  rw [xz] at rv
  exact ⟨z,hz,fix,fun y hy hy' => unique y ⟨hy,hy'⟩,rank.trans (congrArg (vecMulVec T.exitRate) rv)⟩

theorem row_sums (g : ℝ≥0) {z : ℝ} (hz : z<1) (fix : transform T g z=z) :
    (g:ℝ) • (candidate T g z *ᵥ MPH1.ones)=T.exitRate := by
  have eq:=congrArg (MPH1.beta T ⬝ᵥ ·) (T.count_exit (discount g z))
  rw [sub_mulVec,one_mulVec,dotProduct_sub,MPH1.beta_one,Representation.countStep,smul_mulVec,dotProduct_smul,
    smul_eq_mul,show MPH1.beta T ⬝ᵥ (T.resolvent (discount g z) *ᵥ T.exitRate)=z from fix] at eq
  let v:=MPH1.beta T ᵥ* T.resolvent (discount g z)
  have dot : v ⬝ᵥ MPH1.ones=MPH1.beta T ⬝ᵥ (T.resolvent (discount g z) *ᵥ MPH1.ones):=(dotProduct_mulVec ..).symm
  rw [←dot] at eq
  simp only [discount,NNReal.coe_mul,Real.coe_toNNReal _ (sub_nonneg.mpr hz.le)] at eq
  have one : (g:ℝ)*(v ⬝ᵥ MPH1.ones)=1 := by
    apply (mul_left_cancel₀ (sub_pos.mpr hz).ne'); linarith only [eq]
  ext i
  change (g:ℝ)*(∑ j,(T.exitRate i*v j)*1)=T.exitRate i
  simp only [mul_one,←Finset.mul_sum]
  simp only [dotProduct,MPH1.ones,mul_one] at one
  linear_combination T.exitRate i*one

theorem largest_root (g : ℝ≥0) {z : ℝ} (hz : 0≤z) (fix : transform T g z=z) :
    let R:=candidate T g z
    R *ᵥ T.exitRate=z • T.exitRate ∧ T.exitRate≠0 ∧
      ∀ (x : I → ℝ) (y : ℝ), x≠0 → R *ᵥ x=y • x → y≤z := by
  let v:=MPH1.beta T ᵥ* T.resolvent (discount g z)
  have dot : v ⬝ᵥ T.exitRate=z := (dotProduct_mulVec ..).symm.trans fix
  have act (x : I → ℝ) : candidate T g z *ᵥ x=(v ⬝ᵥ x) • T.exitRate := by
    ext i
    change (∑ j,(T.exitRate i*v j)*x j)=(v ⬝ᵥ x)*T.exitRate i
    simp only [mul_assoc,←Finset.mul_sum]; exact mul_comm _ _
  obtain ⟨i,pos⟩:=exit_positive T
  refine ⟨(act _).trans (by rw [dot]),fun e => pos.ne' (congrFun e i),?_⟩
  intro x y hx eigen
  by_cases zero : v ⬝ᵥ x=0
  · rw [act,zero,zero_smul,eq_comm,smul_eq_zero] at eigen
    exact (eigen.resolve_right hx) ▸ hz
  · have e:=congrArg (v ⬝ᵥ ·) eigen
    rw [act,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,dot] at e
    exact le_of_eq ((mul_right_cancel₀ zero ((mul_comm _ _).trans e)).symm)

end LeanQueueingTheory.Queue.PhaseMulti

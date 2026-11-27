import LeanQueueingTheory.Queue.MPH1Population
import LeanQueueingTheory.Markov.LevelClockNormalization

/-! # PH/M/s with finite capacity, equations (7.5.41–53)

A full system keeps the phase restart of a rejected arrival. The departure
rate at level n can be any bounded nonnegative d(n) with d(0)=0, including
the textbook d(n)=min(n,s) times the per-server rate. -/
namespace LeanQueueingTheory.Queue.PhaseMulti
open Matrix Markov Markov.PhaseType PhaseClock
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (T : Representation I)
  (N : ℕ) (g : ℝ≥0) (d : ℕ → ℝ≥0)

noncomputable def accepted (n : ℕ) : Matrix I I ℝ≥0 := if n<N then Matrix.of (reset T) else 0
noncomputable def rejected (n : ℕ) : Matrix I I ℝ≥0 := if n<N then 0 else Matrix.of (reset T)

noncomputable def finitePopulation (empty : d 0=0) (bound : ∀ n,d n≤g) : LevelClock I where
  speed := speed T+g
  positive := add_pos_of_pos_of_nonneg (BatchMarkov.speed_pos _) zero_le
  up := accepted T N
  stay n := Matrix.of (silent T)+MPH1.fixedRate (g-d n)+rejected T N n
  down n := MPH1.fixedRate (d n)
  zero_down := by ext i j; simp [MPH1.fixedRate,empty]
  total n i := by
    have diag (u : ℝ≥0) : ∑ j,MPH1.fixedRate u i j=u:=by simp [MPH1.fixedRate]
    have both : (∑ j,accepted T N n i j)+(∑ j,rejected T N n i j)=exit T i := by
      by_cases h:n<N <;> simp [accepted,rejected,h,reset_sum]
    simp only [Matrix.add_apply,Matrix.of_apply,Finset.sum_add_distrib,diag]
    calc
      _=((∑ j,silent T i j)+((∑ j,accepted T N n i j)+(∑ j,rejected T N n i j)))+((g-d n)+d n) := by ac_rfl
      _=_ := by rw [both,PhaseClock.total,tsub_add_cancel_of_le (bound _)]

/-- Reversing the population recursion uses only finite PH resolvents.
At the top the scale is chosen so the outgoing arrival intensity is one. -/
noncomputable def backwardFrom (seed : I → ℝ) (k : ℕ) : I → ℝ :=
  match k with
  | 0 => seed
  | k+1 => (d (N-k):ℝ) • (backwardFrom seed k ᵥ* (MPH1.A T (d (N-(k+1))))⁻¹)

noncomputable abbrev backward := backwardFrom T N d (MPH1.beta T ᵥ* (MPH1.A T (d N))⁻¹)

theorem backwards_step (seed : I → ℝ) (n : ℕ) (h : n<N) :
    backwardFrom T N d seed (N-n)=(d (n+1):ℝ) • (backwardFrom T N d seed (N-(n+1)) ᵥ* (MPH1.A T (d n))⁻¹) := by
  conv_lhs => rw [show N-n=(N-(n+1))+1 by omega,backwardFrom]
  rw [show N-(N-(n+1))=n+1 by omega,show N-(N-(n+1)+1)=n by omega]

noncomputable def finiteWeight (n : ℕ) : I → ℝ := if n≤N then backward T N d (N-n) else 0

theorem weight_nonnegative (n : ℕ) (i : I) : 0≤finiteWeight T N d n i := by
  have nn (k : ℕ) (j : I) : 0≤backward T N d k j := by
    induction k generalizing j with
    | zero => exact Finset.sum_nonneg fun l _ => mul_nonneg (T.initial l).coe_nonneg (MPH1.A_inverse_nonneg T _ l j)
    | succ k ih =>
      exact mul_nonneg (d (N-k)).coe_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (ih l) (MPH1.A_inverse_nonneg T _ l j))
  unfold finiteWeight; split <;> first | exact nn _ _ | exact le_rfl

theorem top_row : finiteWeight T N d N=MPH1.beta T ᵥ* (MPH1.A T (d N))⁻¹ := by
  simp [finiteWeight,backward,backwardFrom]

theorem below_row (n : ℕ) (h : n<N) : finiteWeight T N d n=
    (d (n+1):ℝ) • (finiteWeight T N d (n+1) ᵥ* (MPH1.A T (d n))⁻¹) := by
  simp only [finiteWeight,if_pos h.le,if_pos (show n+1≤N by omega)]
  exact backwards_step T N d _ n h

theorem row_equation (n : ℕ) : let w:=finiteWeight T N d
    w n ᵥ* MPH1.A T (d n)=(d (n+1):ℝ) • w (n+1)+(if n=N then MPH1.beta T else 0) := by
  dsimp only
  rcases lt_trichotomy n N with h|rfl|h
  · rw [below_row T N d n h,smul_vecMul,vecMul_vecMul,nonsing_inv_mul _ ((MPH1.A T _).isUnit_iff_isUnit_det.mp
      (MPH1.A_unit_all T _)),vecMul_one,if_neg h.ne,add_zero]
  · rw [top_row,vecMul_vecMul,nonsing_inv_mul _ ((MPH1.A T _).isUnit_iff_isUnit_det.mp (MPH1.A_unit_all T _)),vecMul_one]
    simp [finiteWeight]
  · simp [finiteWeight,not_le.mpr h,show ¬n+1≤N by omega,h.ne']

theorem flux (n : ℕ) : let w:=finiteWeight T N d
    w n ⬝ᵥ T.exitRate=(d (n+1):ℝ)*(w (n+1) ⬝ᵥ MPH1.ones)+(if n=N then 1 else 0) := by
  dsimp only
  rw [←MPH1.A_one T (d n),dotProduct_mulVec,row_equation,add_dotProduct,smul_dotProduct,smul_eq_mul]
  split_ifs <;> simp [MPH1.beta_one]

end LeanQueueingTheory.Queue.PhaseMulti

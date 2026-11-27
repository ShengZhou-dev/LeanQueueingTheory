import LeanQueueingTheory.Markov.LevelClockBalance
import LeanQueueingTheory.Queue.MPH1Resolvent

/-! # Population and phase of an M/PH/1 with state-dependent admission

On emptying the queue the next service phase is sampled from the initial
row and held until the next arrival. Hiding this unused phase gives the
usual scalar empty state. -/
namespace LeanQueueingTheory.Queue.MPH1
open Matrix Markov Markov.PhaseType PhaseClock
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def fixedRate (r : ℝ≥0) : Matrix I I ℝ≥0 := fun i j => if i=j then r else 0

private theorem fixed_total (r : ℝ≥0) (i : I) : ∑ j,fixedRate r i j=r := by simp [fixedRate]
omit [Fintype I] in
theorem fixed_real (r : ℝ≥0) : LevelClock.asReal (fixedRate (I:=I) r)=(r:ℝ) • (1 : Matrix I I ℝ) := by
  ext i j; by_cases h:i=j <;> simp [LevelClock.asReal,fixedRate,h]

variable (S : Representation I) (a : ℝ≥0) (q : ℕ → ℝ≥0) (le : ∀ n,q n≤a)

noncomputable def population (bound : ∀ n,q n≤a) : LevelClock I where
  speed := a+speed S
  positive := add_pos_of_nonneg_of_pos zero_le (BatchMarkov.speed_pos _)
  up n := fixedRate (q n)
  stay n := if n=0 then fixedRate (a+speed S-q 0)
    else (Matrix.of (silent S))+fixedRate (a-q n)
  down n := if n=0 then (0 : Matrix I I ℝ≥0) else Matrix.of (reset S)
  zero_down := by simp
  total n i := by
    cases n with
    | zero =>
      simp only [if_true,fixed_total,Matrix.zero_apply,Finset.sum_const_zero,add_zero]
      exact add_tsub_cancel_of_le (le_trans (bound 0) (le_add_of_nonneg_right zero_le))
    | succ n =>
      simp only [Nat.succ_ne_zero,if_false,Matrix.add_apply,Finset.sum_add_distrib,fixed_total,Matrix.of_apply,reset_sum]
      rw [show q (n+1)+((∑ j,silent S i j)+(a-q (n+1)))+exit S i=
        (q (n+1)+(a-q (n+1)))+((∑ j,silent S i j)+exit S i) by ac_rfl,
        add_tsub_cancel_of_le (bound _),total]

theorem silent_matrix : LevelClock.asReal (Matrix.of (silent S))=(speed S:ℝ) • 1+S.generator := by
  ext i j; simp only [LevelClock.asReal,Matrix.of_apply,silent_real,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,mul_ite,mul_one,mul_zero]

theorem reset_row (x : I → ℝ) : x ᵥ* LevelClock.asReal (reset S)=(x ⬝ᵥ S.exitRate) • beta S := by
  ext j
  change (∑ i,x i*(S.exitRate i*(S.initial j:ℝ)))=(∑ i,x i*S.exitRate i)*(S.initial j:ℝ)
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring

theorem restart_row (x : I → ℝ) : x ᵥ* restartRows S=(x ⬝ᵥ ones) • beta S := by
  ext j
  change (∑ i,x i*beta S j)=(∑ i,x i*1)*beta S j
  simp only [mul_one,Finset.sum_mul]

theorem stay_succ (n : ℕ) : LevelClock.asReal ((population S a q le).stay (n+1))=
    ((a:ℝ)+(speed S:ℝ)-(q (n+1):ℝ)) • 1+S.generator := by
  have sum_real (M N : Matrix I I ℝ≥0) : LevelClock.asReal (M+N)=LevelClock.asReal M+LevelClock.asReal N := rfl
  simp only [population,Nat.succ_ne_zero,if_false,sum_real,silent_matrix,fixed_real,NNReal.coe_sub (le _)]
  ext i j; simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; ring

/-- Phase balance and crossing balance follow from one row recursion for
all accepted rates, including the blocked top with zero upward rate. -/
theorem balance (w : ℕ → I → ℝ) (c : ℝ) (first : w 0=c • beta S)
    (rec : ∀ n,w (n+1) ᵥ* A S (q (n+1))=(q n:ℝ) • w n) (n : ℕ) :
    (population S a q le).incomingRow w n=((population S a q le).speed:ℝ) • w n := by
  have flux (m : ℕ) : w (m+1) ⬝ᵥ S.exitRate=(q m:ℝ)*(w m ⬝ᵥ ones) := by
    rw [←A_one S (q (m+1)),dotProduct_mulVec,rec,smul_dotProduct,smul_eq_mul]
  cases n with
  | zero =>
    change (if (0:ℕ)=0 then 0 else _)+w 0 ᵥ* LevelClock.asReal (fixedRate (a+speed S-q 0))+
      w 1 ᵥ* LevelClock.asReal (reset S)=((a+speed S:ℝ≥0):ℝ) • w 0
    simp only [if_true,zero_add,fixed_real,vecMul_smul,vecMul_one,reset_row,flux,first,smul_dotProduct,beta_one,
      smul_eq_mul,mul_one,NNReal.coe_sub (show q 0≤a+speed S from (le 0).trans (le_add_of_nonneg_right zero_le)),NNReal.coe_add]
    ext i; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  | succ n =>
    have eq:=rec n
    simp only [A,B,vecMul_add,vecMul_sub,vecMul_neg,vecMul_smul,vecMul_one,restart_row] at eq
    change (if n+1=0 then 0 else w n ᵥ* LevelClock.asReal (fixedRate (q n)))+
      w (n+1) ᵥ* LevelClock.asReal ((population S a q le).stay (n+1))+
      w (n+1+1) ᵥ* LevelClock.asReal (reset S)=((a+speed S:ℝ≥0):ℝ) • w (n+1)
    rw [if_neg (Nat.succ_ne_zero _),fixed_real,vecMul_smul,vecMul_one,stay_succ,vecMul_add,vecMul_smul,
      vecMul_one,reset_row,flux,←eq,NNReal.coe_add]
    ext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]; ring

end LeanQueueingTheory.Queue.MPH1

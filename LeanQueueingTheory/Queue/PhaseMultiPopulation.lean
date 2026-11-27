import LeanQueueingTheory.Queue.PhaseMultiFiniteLaw
import LeanQueueingTheory.Queue.PhaseMultiRate

/-! # Backward phase recursion below saturation and geometric rows above it -/
namespace LeanQueueingTheory.Queue.PhaseMulti
open Matrix Markov Markov.PhaseType PhaseClock MeasureTheory ProbabilityTheory Set
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (T : Representation I)
  (s : ℕ) (r : ℝ≥0)

noncomputable def departures (n : ℕ) : ℝ≥0 := (min n s:ℕ)*r
theorem departures_le (n : ℕ) : departures s r n≤(s:ℝ≥0)*r :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right n s) zero_le
theorem saturated (n : ℕ) (h : s≤n) : departures s r n=(s:ℝ≥0)*r := by simp [departures,min_eq_right h]

noncomputable def population : LevelClock I where
  speed := speed T+(s:ℝ≥0)*r
  positive := add_pos_of_pos_of_nonneg (BatchMarkov.speed_pos _) zero_le
  up _ := of (reset T)
  stay n := of (silent T)+MPH1.fixedRate ((s:ℝ≥0)*r-departures s r n)
  down n := MPH1.fixedRate (departures s r n)
  zero_down := by ext i j; simp [departures,MPH1.fixedRate]
  total n i := by
    have diag (u : ℝ≥0) : ∑ j,MPH1.fixedRate u i j=u:=by simp [MPH1.fixedRate]
    simp only [Matrix.of_apply,Matrix.add_apply,Finset.sum_add_distrib,reset_sum,diag]
    rw [show exit T i+((∑ j,silent T i j)+((s:ℝ≥0)*r-departures s r n))+departures s r n=
      ((∑ j,silent T i j)+exit T i)+(((s:ℝ≥0)*r-departures s r n)+departures s r n) by ac_rfl,
      total,tsub_add_cancel_of_le (departures_le s r n)]

theorem balance (w : ℕ → I → ℝ) (rec : ∀ n,w n ᵥ* MPH1.A T (departures s r n)=
    (departures s r (n+1):ℝ) • w (n+1)) (n : ℕ) :
    (population T s r).incomingRow w n=((population T s r).speed:ℝ) • w n := by
  let d:=departures s r
  have flux (m : ℕ) : w m ⬝ᵥ T.exitRate=(d (m+1):ℝ)*(w (m+1) ⬝ᵥ MPH1.ones) := by
    rw [←MPH1.A_one T (d m),dotProduct_mulVec,rec,smul_dotProduct,smul_eq_mul]
  have arrive : (if n=0 then 0 else w (n-1) ᵥ* LevelClock.asReal (reset T))=
      ((d n:ℝ)*(w n ⬝ᵥ MPH1.ones)) • MPH1.beta T := by
    cases n with
    | zero => simp [d,departures]
    | succ k => simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,MPH1.reset_row,flux]
  have re : ∀ M P : Matrix I I ℝ≥0,LevelClock.asReal (M+P)=LevelClock.asReal M+LevelClock.asReal P := fun _ _ => rfl
  have h:=rec n
  simp only [MPH1.A,MPH1.B,vecMul_add,vecMul_sub,vecMul_neg,vecMul_smul,vecMul_one,MPH1.restart_row] at h
  change (if n=0 then 0 else w (n-1) ᵥ* LevelClock.asReal (reset T))+
    w n ᵥ* LevelClock.asReal (of (silent T)+MPH1.fixedRate ((s:ℝ≥0)*r-d n))+
    w (n+1) ᵥ* LevelClock.asReal (MPH1.fixedRate (d (n+1)))= ((speed T+(s:ℝ≥0)*r:ℝ≥0):ℝ) • w n
  rw [arrive,re,MPH1.silent_matrix,MPH1.fixed_real,MPH1.fixed_real]
  simp only [d,vecMul_add,vecMul_smul,vecMul_one,NNReal.coe_sub (departures_le s r _),NNReal.coe_add]
  ext j; have e:=congrFun h j
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at e ⊢
  linarith only [e]

noncomputable def tailPhase (g : ℝ≥0) (z : ℝ) := MPH1.beta T ᵥ* T.resolvent (discount g z)

theorem tail_equation (g : ℝ≥0) {z : ℝ} (hz : z<1) (fix : transform T g z=z) :
    tailPhase T g z ᵥ* MPH1.A T g=((g:ℝ)*z) • tailPhase T g z := by
  let v:=tailPhase T g z
  have dot : v ⬝ᵥ T.exitRate=z:=(dotProduct_mulVec ..).symm.trans fix
  have e:=(quadratic_row T g v).mp (candidate_equation T g hz.le fix)
  rw [dot,vecMul_sub,vecMul_smul,vecMul_one] at e
  obtain ⟨i,pos⟩:=exit_positive T
  have f:=congrFun (row_sums T g hz fix) i
  change (g:ℝ)*(∑ k,(T.exitRate i*v k)*1)=T.exitRate i at f
  simp only [mul_one,←Finset.mul_sum] at f
  have one : (g:ℝ)*(v ⬝ᵥ MPH1.ones)=1 := by
    simp only [dotProduct,MPH1.ones,mul_one]; apply mul_left_cancel₀ pos.ne'; linarith only [f]
  change v ᵥ* MPH1.A T g=_ • v
  rw [MPH1.A,MPH1.B,vecMul_add,vecMul_sub,vecMul_neg,vecMul_smul,vecMul_smul,vecMul_one,MPH1.restart_row,smul_smul,one,one_smul,←e]
  ext j; simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]; ring

end LeanQueueingTheory.Queue.PhaseMulti

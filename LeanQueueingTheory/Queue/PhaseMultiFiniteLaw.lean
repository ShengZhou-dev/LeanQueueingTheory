import LeanQueueingTheory.Queue.PhaseMultiFinite

/-! # The backwards PH/M/s(k) rows give a normalized invariant measure -/
namespace LeanQueueingTheory.Queue.PhaseMulti
open Matrix Markov Markov.PhaseType PhaseClock MeasureTheory ProbabilityTheory
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (T : Representation I)
  (N : ℕ) (g : ℝ≥0) (d : ℕ → ℝ≥0) (empty : d 0=0) (bound : ∀ n,d n≤g)

theorem top_flux : finiteWeight T N d N ⬝ᵥ T.exitRate=1 := by
  rw [flux]; simp [finiteWeight]

include empty in
private theorem accepted_in (n : ℕ) : let w:=finiteWeight T N d
    (if n=0 then 0 else w (n-1) ᵥ* LevelClock.asReal (accepted T N (n-1)))=
      ((d n:ℝ)*(w n ⬝ᵥ MPH1.ones)) • MPH1.beta T := by
  dsimp only
  cases n with
  | zero => simp [empty]
  | succ n =>
    simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
    by_cases small:n<N
    · rw [accepted,if_pos small,show LevelClock.asReal (of (reset T))=LevelClock.asReal (reset T) by rfl,
        MPH1.reset_row,flux,if_neg small.ne,add_zero]
    · simp [accepted,small,show LevelClock.asReal (0:Matrix I I ℝ≥0)=0 from rfl,finiteWeight,show ¬n+1≤N by omega]

private theorem rejected_in (n : ℕ) : finiteWeight T N d n ᵥ* LevelClock.asReal (rejected T N n)=
    if n=N then MPH1.beta T else 0 := by
  rcases lt_trichotomy n N with h|rfl|h
  · simp [rejected,h,h.ne,show LevelClock.asReal (0:Matrix I I ℝ≥0)=0 from rfl]
  · simp only [rejected,lt_irrefl,if_false,if_true]
    change finiteWeight T n d n ᵥ* LevelClock.asReal (reset T)=_
    rw [MPH1.reset_row,top_flux,one_smul]
  · simp [finiteWeight,not_le.mpr h,h.ne']

theorem physical_balance (n : ℕ) : let w:=finiteWeight T N d
    let C:=finitePopulation T N g d empty bound
    C.incomingRow w n=(C.speed:ℝ) • w n := by
  let w:=finiteWeight T N d
  have h:=row_equation T N d n
  change w n ᵥ* MPH1.A T (d n)=_ at h
  simp only [MPH1.A,MPH1.B,vecMul_add,vecMul_sub,vecMul_neg,vecMul_smul,vecMul_one,MPH1.restart_row] at h
  have re : ∀ M P : Matrix I I ℝ≥0,LevelClock.asReal (M+P)=LevelClock.asReal M+LevelClock.asReal P := fun _ _ => rfl
  change (if n=0 then 0 else w (n-1) ᵥ* LevelClock.asReal (accepted T N (n-1)))+
    w n ᵥ* LevelClock.asReal (of (silent T)+MPH1.fixedRate (g-d n)+rejected T N n)+
    w (n+1) ᵥ* LevelClock.asReal (MPH1.fixedRate (d (n+1)))= ((speed T+g:ℝ≥0):ℝ) • w n
  rw [accepted_in T N d empty,re,re,MPH1.silent_matrix,MPH1.fixed_real,MPH1.fixed_real]
  simp only [vecMul_add,vecMul_smul,vecMul_one,NNReal.coe_sub (bound n),NNReal.coe_add]
  change _+( _ + finiteWeight T N d n ᵥ* LevelClock.asReal (rejected T N n))+_ = _
  rw [rejected_in]
  ext i
  have e:=congrFun h i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at e ⊢
  dsimp only [w] at e ⊢
  linarith only [e]

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem finite_calendar : let w:=finiteWeight T N d
    let Z:=∑ n ∈ Finset.range (N+1),∑ i,w n i
    let C:=finitePopulation T N g d empty bound
    ∃ π : Measure (ℕ×I),IsProbabilityMeasure π ∧ (∀ t,(Uniformization.transition C.clock.kernel C.speed t).Invariant π) ∧
      ∀ n i,π.real {(n,i)}=Z⁻¹*w n i := by
  let w:=finiteWeight T N d
  have nn:=weight_nonnegative T N d
  have top : 0<∑ i,w N i := by
    by_contra! h
    have zero:=(Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn N i)).mp (le_antisymm h (Finset.sum_nonneg fun i _ => nn N i))
    have eq : w N=0:=funext fun i => zero i (Finset.mem_univ _)
    have f:=top_flux T N d; change w N ⬝ᵥ _=1 at f; rw [eq,zero_dotProduct] at f; norm_num at f
  have pos:=top.trans_le (Finset.single_le_sum (s:=Finset.range (N+1)) (f:=fun n => ∑ i,w n i)
    (fun n _ => Finset.sum_nonneg fun i _ => nn n i) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  exact (finitePopulation T N g d empty bound).finite_weights w nn N (fun n h => if_neg (not_le.mpr h)) pos
    (physical_balance T N g d empty bound)

end LeanQueueingTheory.Queue.PhaseMulti

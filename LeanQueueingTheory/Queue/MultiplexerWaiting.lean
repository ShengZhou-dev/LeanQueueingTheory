import LeanQueueingTheory.Queue.MultiplexerBalance

/-! # Offered and admitted delays from the actual number of Erlang stages -/
namespace LeanQueueingTheory.Queue.StatisticalMultiplexer.Parameters
open MeasureTheory ProbabilityTheory Markov LeanQueueingTheory.Probability.Erlang
open scoped NNReal ENNReal
variable (P : StatisticalMultiplexer.Parameters) {K n : ℕ}

/-- FCFS waiting sees m independent residual exponential stages, including
the memoryless residual of the stage currently in service. -/
noncomputable def waitLaw (m : ℕ) (r : ℝ) (hr : 0<r) :=
  law (⟨fun _ : Fin m => r,fun _ => hr⟩ : LeanQueueingTheory.Probability.Erlang.Parameters (Fin m))

theorem stage_wait (m : ℕ) {r : ℝ} (hr : 0<r) :
    (∫ t : ℝ,t ∂waitLaw m r hr)=(m:ℝ)/r := by
  simp [waitLaw,mean,div_eq_mul_inv]

def waitingCount (n m : ℕ) := (m-1)/n
def reward (n m : ℕ) : ℕ := ∑ j ∈ Finset.range m,j/n

theorem arrival_reward {n : ℕ} (hn : 0<n) (m : ℕ) : reward n (m+n)=reward n m+m := by
  induction m with
  | zero =>
    simp only [zero_add,reward,Finset.range_zero,Finset.sum_empty,add_zero]
    exact Finset.sum_eq_zero fun j h => Nat.div_eq_of_lt (Finset.mem_range.mp h)
  | succ m ih =>
    rw [show m+1+n=(m+n)+1 by omega]
    change (∑ j ∈ Finset.range ((m+n)+1),j/n)=(∑ j ∈ Finset.range (m+1),j/n)+(m+1)
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.add_div_right _ hn]
    change reward n (m+n)+_=reward n m+_+_
    omega

private theorem service_reward (n m : ℕ) :
    reward n (m-1)+waitingCount n m=reward n m := by
  cases m with
  | zero => simp [reward,waitingCount]
  | succ m => simp [reward,waitingCount,Finset.sum_range_succ]

noncomputable def arrivalWork (x : PhaseState K n) : ℝ :=
  if admits x then (P.arrival x.1:ℝ)*x.2.val else 0

theorem reward_generator (hn : 0<n) (x : PhaseState K n) :
    (P.process K n).generator (fun y => (reward n y.2.val:ℝ)) x=
      P.arrivalWork x-(P.service:ℝ)*waitingCount n x.2.val := by
  rw [P.generator]
  simp only [sub_self,mul_zero,zero_add,serve]
  have s : (reward n (x.2.val-1):ℝ)+(waitingCount n x.2.val:ℝ)=reward n x.2.val := by
    exact_mod_cast service_reward n x.2.val
  have a : (reward n (x.2.val+n):ℝ)=(reward n x.2.val:ℝ)+x.2.val := by exact_mod_cast arrival_reward hn x.2.val
  by_cases ok : admits x
  · simp only [offered,dif_pos ok,arrivalWork,if_pos ok,a,add_sub_cancel_left]
    split_ifs with h
    · simp [h,waitingCount]
    · linear_combination (P.service:ℝ)*s
  · simp only [offered,dif_neg ok,arrivalWork,if_neg ok,sub_self,mul_zero,zero_add,zero_sub]
    split_ifs with h
    · simp [h,waitingCount]
    · linear_combination (P.service:ℝ)*s

/-- The mean number waiting equals offered intensity times mean delay per
offer when a rejected offer is assigned zero wait. Dividing by admitted
intensity gives the mean among accepted customers. -/
theorem wait_occupation (hn : 0<n) (π : Measure (PhaseState K n)) [IsProbabilityMeasure π]
    (stat : (P.process K n).kernel.Invariant π) :
    (∑ x,π.real {x}*P.arrivalWork x)=(P.service:ℝ)*(∑ x,π.real {x}*waitingCount n x.2.val) := by
  have h:=(P.process K n).invariant_test π stat (fun x => (reward n x.2.val:ℝ)) (Integrable.of_finite)
  rw [integral_fintype .of_finite] at h
  simp only [P.reward_generator hn,smul_eq_mul,measureReal_def,mul_sub,Finset.sum_sub_distrib] at h
  rw [Finset.mul_sum]
  change _=_
  simpa only [measureReal_def,mul_left_comm (P.service:ℝ)] using sub_eq_zero.mp h

end LeanQueueingTheory.Queue.StatisticalMultiplexer.Parameters

import LeanQueueingTheory.Queue.ReservedChannels
import LeanQueueingTheory.Queue.ErlangLoss

/-! # Truncated-Poisson background in a saturated shared pool -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open Markov QuasiBirthDeath MeasureTheory
open scoped NNReal
variable {s : ℕ} (P : Pool s)

noncomputable def load₂ := P.lossArrival/P.lossService
noncomputable def phaseProb (m : ℕ) (j : Fin (s+1)) : ℝ := (ErlangLoss.law P.load₂ m).real {j.val}

theorem phaseProb_total {m : ℕ} (hm : m≤s) : ∑ j,P.phaseProb m j=1 := by
  let v (k : ℕ) := (ErlangLoss.law P.load₂ m).real {k}
  change (∑ j : Fin (s+1),v j.val)=1
  rw [Fin.sum_univ_eq_sum_range,←Finset.sum_range_add_sum_Ico v (show m+1≤s+1 by omega)]
  have zero : ∑ j ∈ Finset.Ico (m+1) (s+1),v j=0 := by
    apply Finset.sum_eq_zero; intro j hj
    have ge:=(Finset.mem_Ico.mp hj).1
    simp [v,ErlangLoss.mass,show ¬j≤m by omega]
  rw [zero,add_zero]
  calc
    _ = ∑ j ∈ Finset.range (m+1), ErlangLoss.weight P.load₂ j/ErlangLoss.normalizer P.load₂ m := by
      apply Finset.sum_congr rfl; intro j hj
      unfold v; rw [ErlangLoss.mass,if_pos (by have := Finset.mem_range.mp hj; omega)]
    _ = 1 := by rw [←Finset.sum_div,←ErlangLoss.normalizer,div_self (ErlangLoss.normalizer_pos ..).ne']

def birth₂ (m : ℕ) (r : ℝ) (j : Fin (s+1)) := if j.val<m then r else 0

theorem phase_flow (m : ℕ) (j : Fin s) :
    P.phaseProb m j.castSucc*birth₂ m P.lossArrival j.castSucc=
      P.phaseProb m j.succ*((j.succ.val:ℝ)*P.lossService) := by
  have h:=(ErlangLoss.detailed_balance P.load₂ m P.lossService) j.val
  have load : (P.load₂:ℝ)*P.lossService=P.lossArrival :=
    div_mul_cancel₀ _ (NNReal.coe_pos.mpr P.loss_pos).ne'
  simpa only [phaseProb,birth₂,Fin.val_castSucc,Fin.val_succ,load] using h

theorem phase_test {m : ℕ} (hm : m≤s) (g : Fin (s+1) → ℝ) :
    ∑ j,P.phaseProb m j*(birth₂ m P.lossArrival j*(g (up j)-g j)+
      ((j.val:ℝ)*P.lossService)*(g (down j)-g j))=0 := by
  simp only [mul_add,Finset.sum_add_distrib,←mul_assoc]
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (f := fun j => P.phaseProb m j*(j.val:ℝ)*P.lossService*(g (down j)-g j))]
  have last : birth₂ m P.lossArrival (Fin.last s)=0 := if_neg (by simpa using Nat.not_lt.mpr hm)
  rw [last]; simp only [mul_zero,zero_mul,Fin.val_zero,Nat.cast_zero,add_zero,zero_add]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro j _
  have u : up j.castSucc=j.succ := Fin.ext (min_eq_left (by have := j.isLt; change j.val+1≤s; omega))
  have d : down j.succ=j.castSucc := Fin.ext (by simp [down])
  rw [P.phase_flow m j,u,d]; ring

theorem admitted_mass {m : ℕ} (hm : m≤s) :
    ∑ j : Fin (s+1),(if j.val<m then P.phaseProb m j else 0)=1-ErlangLoss.blocking P.load₂ m := by
  let k : Fin (s+1):=⟨m,by omega⟩
  have e (j : Fin (s+1)) : (if j.val<m then P.phaseProb m j else 0)=
      P.phaseProb m j-(if j=k then ErlangLoss.blocking P.load₂ m else 0) := by
    by_cases h : j.val<m
    · simp [h,show j≠k by intro eq; subst j; exact (lt_irrefl m) h]
    · by_cases eq : j=k
      · subst j; simp [phaseProb,k,ErlangLoss.full_probability]
      · have ne : j.val≠m:=fun he => eq (Fin.ext he)
        simp [h,eq,phaseProb,ErlangLoss.mass,show ¬j.val≤m by omega]
  simp_rw [e]; rw [Finset.sum_sub_distrib,P.phaseProb_total hm]; simp

theorem phase_mean {m : ℕ} (hm : m≤s) :
    ∑ j : Fin (s+1),P.phaseProb m j*j.val=(P.load₂:ℝ)*(1-ErlangLoss.blocking P.load₂ m) := by
  have h:=P.phase_test hm (fun j => (j.val:ℝ))
  have e (j : Fin (s+1)) : birth₂ m P.lossArrival j*((up j).val-(j.val:ℝ))+
      ((j.val:ℝ)*P.lossService)*((down j).val-(j.val:ℝ))=birth₂ m P.lossArrival j-(j.val:ℝ)*P.lossService := by
    have de : ((j.val:ℝ)*P.lossService)*((down j).val-(j.val:ℝ))= -((j.val:ℝ)*P.lossService) := by
      rcases j with ⟨v,hv⟩; cases v <;> simp [down]
    rw [de]; by_cases pos : j.val<m
    · have bound : j.val+1≤s := by omega
      simp [birth₂,pos,up,min_eq_left bound,sub_eq_add_neg]
    · simp [birth₂,pos,sub_eq_add_neg]
  simp_rw [e,mul_sub,Finset.sum_sub_distrib] at h
  have b (j : Fin (s+1)) : P.phaseProb m j*birth₂ m P.lossArrival j=
      (if j.val<m then P.phaseProb m j else 0)*P.lossArrival := by by_cases e : j.val<m <;> simp [e,birth₂]
  simp_rw [b,←mul_assoc,←Finset.sum_mul,P.admitted_mass hm] at h
  apply (mul_left_inj' (NNReal.coe_pos.mpr P.loss_pos).ne').mp
  change _=((P.lossArrival:ℝ)/P.lossService*(1-ErlangLoss.blocking P.load₂ m))*P.lossService
  rw [mul_right_comm,div_mul_cancel₀ _ (NNReal.coe_pos.mpr P.loss_pos).ne',mul_comm (P.lossArrival:ℝ)]
  linarith

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool

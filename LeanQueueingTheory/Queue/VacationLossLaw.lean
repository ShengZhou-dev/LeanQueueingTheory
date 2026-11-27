import LeanQueueingTheory.Queue.VacationThroughput
import LeanQueueingTheory.Queue.VacationBlocking
import LeanQueueingTheory.Markov.TypicalCustomerPosition

/-! # Customer throughput, blocking and setup frequency on a common time scale -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory Matrix Set Markov ConservativeGenerator BatchAdmission Stage
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
variable (A : Input I (k+1)) (p : Policy) (v : VacationFlow.Policy) (D : Periods) (w : State (k+1) I → ℝ)

theorem customer_service_flux (proper : IsUnit (A.jump p 0 0)) (hw : ∀ x,0≤w x)
    (inv : w ᵥ* embedded A p v D=w) :
    (∑ b,waitingRate A p D w .customer b univ)=ENNReal.ofReal (∑ x,starts w busy x) := by
  let L (x : State (k+1) I) := levelTime A p D w x.1.1 (x.1.2,x.2)
  have pos (x) : 0≤L x := level_nonneg A p D w proper hw _ _
  have each (x : State (k+1) I) :
      (∑ b,∑ j,ENNReal.ofReal (A.batch j x.2 b)*(ENNReal.ofReal (L x)*(admitted p x.1.2 (j.val+1):ℝ≥0∞)))=
      ENNReal.ofReal (L x*gain A p (x.1.2,x.2)) := by
    rw [gain_rate,ENNReal.ofReal_mul (pos x)]
    have nn (b : I) (j : Level (k+1)) : 0≤A.batch j x.2 b*(admitted p x.1.2 (j.val+1):ℝ) :=
      mul_nonneg (A.nonneg ..) (Nat.cast_nonneg _)
    rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => Finset.sum_nonneg (fun j _ => nn b j))]
    simp only [ENNReal.ofReal_sum_of_nonneg (fun j _ => nn _ j),ENNReal.ofReal_mul (A.nonneg ..),ENNReal.ofReal_natCast,Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => mul_left_comm ..
  have nn (x : State (k+1) I) : 0≤L x*gain A p (x.1.2,x.2) := mul_nonneg (pos x)
    (by rw [gain_rate]; exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ => mul_nonneg (A.nonneg ..) (Nat.cast_nonneg _))
  simp only [accepted_flux,level_mass A p D w hw,labels]
  rw [Finset.sum_comm]
  change (∑ x,∑ b,∑ j,ENNReal.ofReal (A.batch j x.2 b)*(ENNReal.ofReal (L x)*(admitted p x.1.2 (j.val+1):ℝ≥0∞)))=_
  simp_rw [each]; rw [←ENNReal.ofReal_sum_of_nonneg (fun x _ => nn x),←cycle_throughput A p v D w proper inv]
  simp only [L,Fintype.sum_prod_type,dotProduct]

theorem setup_frequency (clock : ℝ) (pos : 0<clock) (mean : 0<∫ t,t ∂D.setup.law) :
    (∑ a,cycleOccup A p D w setup a)/clock/(∫ t,t ∂D.setup.law)=
      (∑ x,starts w setup x)/clock := by
  rw [ordinary_time A p D w setup (by simp [ordinary]),duration]
  field_simp

variable (B : BatchMarkov I)

theorem loss_probability (tag : Sampling) (pos : (∑ b,offered B p D w tag b)≠0)
    (finite : (∑ b,offered B p D w tag b)≠⊤) :
    (∑ b,waitingRate (B.capped (k+1)) p D w tag b univ)/(∑ b,offered B p D w tag b)+
      (∑ b,rejected B p D w tag b)/(∑ b,offered B p D w tag b)=1 := by
  simp only [div_eq_mul_inv]
  rw [←add_mul,←Finset.sum_add_distrib]
  simp_rw [loss_split]
  exact ENNReal.mul_inv_cancel pos finite

end LeanQueueingTheory.Queue.VacationBoundary

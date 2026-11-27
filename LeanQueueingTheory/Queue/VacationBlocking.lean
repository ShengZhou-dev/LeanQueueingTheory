import LeanQueueingTheory.Queue.VacationPalmWait

/-! # True BMAP marks, customer loss and whole-batch loss -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory Matrix Set Markov ConservativeGenerator BatchAdmission Stage
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ}
variable (B : BatchMarkov I) (p : Policy) (D : Periods) (w : State K I → ℝ)

/-- Reward each original positive-size mark at its pre-arrival state.
The background phase may change even if the offered batch is rejected. -/
noncomputable def markedRate (b : I) (reward : Level K → ℕ → ℕ) :=
  ∑ x : State K I, atLevel (B.capped K) p D w x.1.1 x.1.2 x.2 univ *
    ∑' k,ENNReal.ofReal (B.batch k x.2 b)*(reward x.1.2 (k+1):ℝ≥0∞)

theorem selected_rate (tag : Sampling) (b : I) :
    waitingRate (B.capped K) p D w tag b univ=
      markedRate B p D w b (fun n size => labels tag (admitted p n size)) := by
  rw [accepted_flux,markedRate]
  apply Finset.sum_congr rfl; intro x _
  rw [←admitted_buckets B p x.1.2 x.2 b (fun c => (labels tag c:ℝ≥0∞)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem labels_mono (tag : Sampling) : Monotone (labels tag) := by
  cases tag with
  | first => exact fun a b h => min_le_min_left _ h
  | customer => exact fun _ _ h => h

noncomputable def rejected (tag : Sampling) (b : I) :=
  markedRate B p D w b (fun n size => labels tag size-labels tag (admitted p n size))

noncomputable def offered (tag : Sampling) (b : I) :=
  markedRate B p D w b (fun _ size => labels tag size)

theorem loss_split (tag : Sampling) (b : I) :
    waitingRate (B.capped K) p D w tag b univ+rejected B p D w tag b=offered B p D w tag b := by
  rw [selected_rate,rejected,offered,markedRate,markedRate,markedRate,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [←mul_add,←ENNReal.tsum_add]; congr 1
  apply tsum_congr; intro k
  rw [←mul_add,←Nat.cast_add,Nat.add_sub_of_le (labels_mono tag (count_le_size p x.1.2 (k+1)))]

theorem first_lost (n : Level K) (k : ℕ) :
    labels .first (k+1)-labels .first (admitted p n (k+1))=
      match p with | .partialBatch => if n=Fin.last K then 1 else 0
                   | .wholeBatch => if K-n.val<k+1 then 1 else 0 := by
  cases p with
  | partialBatch => simp only [first_label,Nat.succ_ne_zero,if_false,group_loss_partial]; split <;> rfl
  | wholeBatch => simp only [first_label,Nat.succ_ne_zero,if_false,group_loss_whole]; split <;> rfl

theorem offered_reward (proper : IsUnit ((B.capped K).jump p 0 0)) (hw : ∀ x,0≤w x) (b : I) (f : ℕ → ℕ) :
    markedRate B p D w b (fun _ size => f size)=∑ a,ENNReal.ofReal (timePhase (B.capped K) p D w a)*
      ∑' k,ENNReal.ofReal (B.batch k a b)*(f (k+1):ℝ≥0∞) := by
  rw [markedRate,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  dsimp only at *
  rw [←Finset.sum_mul,Fintype.sum_prod_type]
  simp only [phase_mass (B.capped K) p D w hw,timePhase,Finset.sum_apply]
  rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => occupation_nonneg (B.capped K) p D proper w hw m a)]

end LeanQueueingTheory.Queue.VacationBoundary

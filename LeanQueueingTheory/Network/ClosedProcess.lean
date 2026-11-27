import LeanQueueingTheory.Network.ClosedProduct
import LeanQueueingTheory.Markov.FiniteJumpRates

/-! # A continuous-time Gordon–Newell network on its population class

An occupied station completes service at its state-dependent total rate, then
routes the customer to its next station. Distinct routing events leading to
the same state are added, including self-routing. The finite state space
bounds all rates even for service-rate functions unbounded on the naturals.
-/
namespace LeanQueueingTheory.Network.ClosedProduct
open MeasureTheory ProbabilityTheory Set LeanQueueingTheory.Markov
open scoped ENNReal NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ}

abbrev Configuration (I : Type*) [Fintype I] [DecidableEq I] (M : ℕ) := ↥(states I M)

def move (n : Configuration I M) (i j : I) : Configuration I M :=
  if h : 0 < n.val i then
    ⟨addCustomer (removeCustomer n.val i) j,(mem_states ..).mpr
      ((transfer_preserves_population n.val j i h).trans ((mem_states ..).mp n.property))⟩
  else n

theorem move_val (n : Configuration I M) (i j : I) (hi : 0 < n.val i) :
    (move n i j).val = addCustomer (removeCustomer n.val i) j := by simp [move,hi]

theorem move_occupied (n : Configuration I M) (i j : I) (hi : 0 < n.val i) :
    0 < (move n i j).val j := by simp [move_val _ _ _ hi,addCustomer]

omit [Fintype I] in
private theorem remove_add (n : I → ℕ) (j : I) : removeCustomer (addCustomer n j) j = n := by
  ext k
  by_cases hk : k=j <;> simp [removeCustomer,addCustomer,Function.update,hk]

theorem return_move (n : Configuration I M) (i j : I) (hi : 0 < n.val i) :
    move (move n i j) j i = n := by
  apply Subtype.ext
  rw [move_val _ _ _ (move_occupied _ _ _ hi),move_val _ _ _ hi,remove_add,restore n.val hi]

noncomputable def eventRate (R : Routing I) (d : I → ℕ → ℝ≥0) (n : Configuration I M) (i j : I) :=
  if 0 < n.val i then d i (n.val i)*R.route i j else 0

noncomputable def jumpRate (R : Routing I) (d : I → ℕ → ℝ≥0) (n m : Configuration I M) : ℝ≥0 :=
  ∑ i, ∑ j, if move n i j = m then eventRate R d n i j else 0

theorem total_jump (R : Routing I) (d : I → ℕ → ℝ≥0) (n : Configuration I M) :
    ∑ m, (jumpRate R d n m : ℝ) = ∑ i, ∑ j, (eventRate R d n i j : ℝ) := by
  simp only [jumpRate,NNReal.coe_sum,apply_ite (fun x : ℝ≥0 => (x:ℝ)),NNReal.coe_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp

/-- Incoming flux for a single directed routing label, including an empty
destination and a self-route. The inverse move specifies its sole predecessor. -/
theorem incoming (R : Routing I) (d : I → ℕ → ℝ≥0) (p : Configuration I M → ℝ)
    (n : Configuration I M) (i j : I) :
    (∑ m, p m * (if move m i j = n then (eventRate R d m i j : ℝ) else 0)) =
      if 0 < n.val j then p (move n j i) * d i (removeCustomer n.val j i+1) * R.route i j else 0 := by
  classical
  by_cases hj : 0 < n.val j
  · rw [if_pos hj,Finset.sum_eq_single (move n j i)]
    · rw [if_pos (return_move n j i hj),eventRate,if_pos (move_occupied _ _ _ hj),NNReal.coe_mul,
        move_val _ _ _ hj]
      simp [addCustomer,mul_assoc]
    · intro m _ hm
      by_cases hi : 0 < m.val i
      · have ne : move m i j ≠ n := by
          intro he
          exact hm (he ▸ (return_move m i j hi).symm)
        simp [ne]
      · simp [eventRate,hi]
    · simp
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hi : 0 < m.val i
    · have ne : move m i j ≠ n := fun he => hj (he ▸ move_occupied m i j hi)
      simp [ne]
    · simp [eventRate,hi]

theorem class_mass_pos (w : I → ℕ → ℝ) (hw : ∀ i k, 0 < w i k) (o : I) (n : Configuration I M) :
    0 < mass w M n.val := by
  rw [mass,if_pos n.property]
  exact div_pos (Finset.prod_pos (fun i _ => hw i (n.val i))) (normalizer_pos w hw M o)

noncomputable def classLaw (w : I → ℕ → ℝ) (hw : ∀ i k, 0 < w i k) (M : ℕ) (o : I) : PMF (Configuration I M) :=
  PMF.ofFintype (fun n => ENNReal.ofReal (mass w M n.val)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => (class_mass_pos w hw o n).le),
      Finset.sum_coe_sort,normalize w hw M o,ENNReal.ofReal_one])

theorem class_mass (w : I → ℕ → ℝ) (hw : ∀ i k, 0 < w i k) (o : I) (n : Configuration I M) :
    (classLaw w hw M o).toMeasure.real {n} = mass w M n.val := by
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ n (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (class_mass_pos w hw o n).le

variable (R : Routing I) (x : I → ℝ≥0) (hx : ∀ i, 0 < x i) (d : I → ℕ → ℝ≥0)
    (hd : ∀ i k, 0 < d i (k+1)) (o : I)

noncomputable abbrev equilibrium (M : ℕ) := (classLaw _ (localWeight_pos x hx (fun i k => (d i k:ℝ)) hd) M o).toMeasure

/-- Balance for the generator of the routed process. For a fixed destination
the incoming states are precisely the inverse transfers. -/
theorem global_balance (ht : R.Traffic (fun _ => 0) x) (closed : ∀ i, R.exitProb i = 0) (M : ℕ) :
    FiniteJumpRates.GlobalBalance (jumpRate R d) (equilibrium x hx d hd o M) := by
  let w := localWeight x (fun i k => (d i k:ℝ))
  let p := fun n : Configuration I M => mass w M n.val
  intro n
  simp only [equilibrium,class_mass,total_jump]
  change (∑ m, p m * (jumpRate R d m n : ℝ)) = p n * ∑ i, ∑ j, (eventRate R d n i j:ℝ)
  let F := fun (m : Configuration I M) i j => p m * (if move m i j = n then (eventRate R d m i j:ℝ) else 0)
  have a (m : Configuration I M) : p m * (jumpRate R d m n:ℝ) = ∑ i, ∑ j, F m i j := by
    simp only [F,jumpRate,NNReal.coe_sum,apply_ite (fun x : ℝ≥0 => (x:ℝ)),NNReal.coe_zero,Finset.mul_sum]
  have incoming_at (j : I) : (∑ i, ∑ m, F m i j) = if 0 < n.val j then p n*d j (n.val j) else 0 := by
    simp only [F,incoming]
    by_cases hj : 0 < n.val j
    · simp only [if_pos hj]
      simp only [p,move_val _ _ _ hj]
      exact closed_node_balance R x ht w (fun i k => (d i k:ℝ)) (localWeight_step x (fun i k => (d i k:ℝ)) hd) M n.val n.property j hj
    · simp [hj]
  have leaving (i : I) : (∑ j, (eventRate R d n i j:ℝ)) = if 0 < n.val i then (d i (n.val i):ℝ) else 0 := by
    have row : (∑ j, (R.route i j:ℝ)) = 1 := by simpa [closed] using R.row_sum i
    by_cases hi : 0 < n.val i <;> simp [eventRate,hi,← Finset.mul_sum,row]
  simp_rw [a,leaving,Finset.mul_sum]
  calc
    _ = ∑ j, ∑ i, ∑ m, F m i j := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (f := fun m j => F m _ j)]
      rw [Finset.sum_comm]
    _ = _ := by simp only [incoming_at,mul_ite,mul_zero]

theorem stationary (ht : R.Traffic (fun _ => 0) x) (closed : ∀ i, R.exitProb i = 0) (M : ℕ) (t : ℝ≥0) :
    let q := jumpRate (M := M) R d
    (Uniformization.transition (FiniteJumpRates.kernel q) (FiniteJumpRates.speed q) t).Invariant (equilibrium x hx d hd o M) :=
  FiniteJumpRates.stationary _ _ (global_balance R x hx d hd o ht closed M) t

end LeanQueueingTheory.Network.ClosedProduct

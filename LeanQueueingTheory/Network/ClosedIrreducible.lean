import LeanQueueingTheory.Network.ClosedProcess

/-! # Uniqueness on every irreducible closed population class

A single customer can follow any positive routing path while the other
customers stay in place. Moving all customers to one hub connects the whole
class, including a population of zero or a network with just one station.
-/
namespace LeanQueueingTheory.Network.ClosedProduct
open MeasureTheory ProbabilityTheory Set LeanQueueingTheory.Markov
open scoped NNReal

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ}
    (R : Routing I) (d : I → ℕ → ℝ≥0) (hd : ∀ i k, 0 < d i (k+1))

abbrev Reachable (n m : Configuration I M) :=
  Relation.ReflTransGen (fun l k : Configuration I M => 0 < (FiniteJumpRates.kernel (jumpRate R d) l).real {k}) n m

include hd

private theorem route_step (n : Configuration I M) (i j : I) (hi : 0 < n.val i) (hij : 0 < R.route i j) :
    Reachable R d n (move n i j) := by
  by_cases he : n=move n i j
  · rw [← he]
  apply Relation.ReflTransGen.single
  let q := jumpRate (M := M) R d
  have hc : 0 < q n (move n i j) := by
    have hs (u v : I) : 0 ≤ (if move n u v = move n i j then eventRate R d n u v else 0) := zero_le
    have hj := Finset.single_le_sum (fun v _ => hs i v) (Finset.mem_univ j)
    have hh := Finset.single_le_sum (fun u _ => Finset.sum_nonneg (s := Finset.univ) (fun v _ => hs u v)) (Finset.mem_univ i)
    simp only at hj
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact lt_of_lt_of_le (by rw [eventRate,if_pos hi,hk]; exact mul_pos (hd i k) hij) (hj.trans hh)
  have h := FiniteJumpRates.scaled_row q n (move n i j)
  rw [if_neg he,add_zero] at h
  exact pos_of_mul_pos_left (h.trans_gt (show 0 < (q n (move n i j):ℝ) from hc)) (FiniteJumpRates.speed_pos q).le

private theorem route_path (conn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < R.route i j) i j)
    (n : Configuration I M) (i j : I) (hi : 0 < n.val i) : Reachable R d n (move n i j) := by
  let m := removeCustomer n.val i
  let z (l : I) : Configuration I M := ⟨addCustomer m l, (move_val n i l hi ▸ (move n i l).property)⟩
  have hzi : z i = n := Subtype.ext (restore n.val hi)
  have hpath (l : I) (h : Relation.ReflTransGen (fun i j => 0 < R.route i j) i l) : Reachable R d (z i) (z l) := by
    induction h with
    | refl => exact .refl
    | @tail l k _ edge ih =>
      have hbusy : 0 < (z l).val l := by simp [z,addCustomer]
      have he : move (z l) l k = z k := by
        apply Subtype.ext
        rw [move_val _ _ _ hbusy]
        change addCustomer (removeCustomer (addCustomer m l) l) k = addCustomer m k
        congr 1
        ext u
        by_cases hu : u=l <;> simp [removeCustomer,addCustomer,Function.update,hu]
      exact ih.trans (he ▸ route_step R d hd (z l) l k hbusy edge)
  have h := hpath j (conn i j)
  rw [hzi] at h
  exact (show z j = move n i j from Subtype.ext (move_val n i j hi).symm) ▸ h

theorem communicates (conn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < R.route i j) i j)
    (o : I) (n m : Configuration I M) : Reachable R d n m := by
  classical
  let hub : Configuration I M := ⟨Pi.single o M,by simp⟩
  have toHub (k : ℕ) : ∀ v : Configuration I M, M-v.val o = k →
      Reachable R d v hub ∧ Reachable R d hub v := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      have total := (mem_states ..).mp v.property
      by_cases vk : v=hub
      · subst v; exact ⟨.refl,.refl⟩
      have has : ∃ i, i ≠ o ∧ 0 < v.val i := by
        by_contra! empty
        have hvo : v.val o = M := by
          apply Eq.trans _ total
          symm
          apply Finset.sum_eq_single o
          · intro i _ hi; exact Nat.le_zero.mp (empty i hi)
          · simp
        apply vk
        apply Subtype.ext
        ext i
        change v.val i = (Pi.single o M : I → ℕ) i
        by_cases hi : i=o
        · simpa [hi] using hvo
        · simpa [Pi.single_apply,hi] using Nat.le_zero.mp (empty i hi)
      obtain ⟨i,hi,hn⟩ := has
      let w := move v i o
      have hw : w.val o = v.val o + 1 := by simp [w,move_val _ _ _ hn,removeCustomer,addCustomer,hi.symm]
      have hwle : w.val o ≤ M := (Finset.single_le_sum (fun i _ => Nat.zero_le (w.val i)) (Finset.mem_univ o)).trans_eq
        ((mem_states ..).mp w.property)
      obtain ⟨go,back⟩ := ih (M-w.val o) (by omega) w rfl
      have vr := route_path R d hd conn v i o hn
      have wv := route_path R d hd conn w o i (move_occupied v i o hn)
      rw [show move w o i = v from return_move v i o hn] at wv
      exact ⟨vr.trans go,back.trans wv⟩
  exact (toHub _ n rfl).1.trans (toHub _ m rfl).2

theorem unique_stationary (x : I → ℝ≥0) (hx : ∀ i, 0 < x i)
    (ht : R.Traffic (fun _ => 0) x) (closed : ∀ i, R.exitProb i = 0)
    (conn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < R.route i j) i j) (o : I)
    (π : Measure (Configuration I M)) [IsProbabilityMeasure π]
    (hπ : ∀ t, (Uniformization.transition (FiniteJumpRates.kernel (jumpRate R d))
      (FiniteJumpRates.speed (jumpRate (M := M) R d)) t).Invariant π) :
    π = equilibrium x hx d hd o M := by
  let q := jumpRate (M := M) R d
  apply FiniteInvariant.unique (FiniteJumpRates.kernel q)
  · exact (FiniteJumpRates.invariant_iff q _).mpr (global_balance R x hx d hd o ht closed M)
  · exact (FiniteJumpRates.invariant_iff q _).mpr ((FiniteJumpRates.stationary_iff q π).mp hπ)
  · intro i; rw [equilibrium,class_mass]; exact class_mass_pos _ (localWeight_pos x hx (fun l k => (d l k:ℝ)) hd) o i
  · exact communicates R d hd conn o

end LeanQueueingTheory.Network.ClosedProduct

import LeanQueueingTheory.Network.JacksonProcess

/-! # Uniqueness of the open-network stationary law

It suffices that every station can send a customer to an exit. Even a station
with no traffic from the outside can be drained from an arbitrary initial
population. No positivity assumption on the external arrival rates is needed.
-/
namespace LeanQueueingTheory.Network.Jackson
open MeasureTheory ProbabilityTheory LeanQueueingTheory.Markov
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (R : Routing I) (e v : I → ℝ≥0) (s : I → ℕ)

abbrev Reaches (n m : I → ℕ) := Relation.ReflTransGen
  (fun n m => 0 < Uniformization.transition (events R e v s).kernel (events R e v s).speed 1 n {m}) n m

variable (hs : ∀ i, 0 < s i) (hv : ∀ i, 0 < v i)

include hs hv in
theorem drain_customer (op : R.Open) (n : I → ℕ) (i : I) :
    Reaches R e v s (addCustomer n i) n := by
  obtain ⟨o,path,exit⟩ := op i
  have work (j : I) : 0 < service s v j (addCustomer n j j) := by
    simp only [service,addCustomer,Function.update_self]
    exact mul_pos (by exact_mod_cast (lt_min (Nat.succ_pos _) (hs j))) (hv j)
  have route (j : I) (hij : Relation.ReflTransGen (fun i j => 0 < R.route i j) i j) :
      Reaches R e v s (addCustomer n i) (addCustomer n j) := by
    induction hij with
    | refl => exact .refl
    | @tail j k _ hjk ih =>
      have h := (events R e v s).positive_move (addCustomer n j) (.inr (.inr (j,k))) (mul_pos (work j) hjk)
      change 0 < Uniformization.transition (events R e v s).kernel (events R e v s).speed 1 (addCustomer n j) {addCustomer (removeCustomer (addCustomer n j) j) k} at h
      rw [remove_add] at h
      exact ih.tail h
  have h := (events R e v s).positive_move (addCustomer n o) (.inr (.inl o)) (mul_pos (work o) exit)
  change 0 < Uniformization.transition (events R e v s).kernel (events R e v s).speed 1 (addCustomer n o) {removeCustomer (addCustomer n o) o} at h
  rw [remove_add] at h
  exact (route o path).tail h

include hs hv in
theorem drain (op : R.Open) (n : I → ℕ) : Reaches R e v s n 0 := by
  suffices H : ∀ k (m : I → ℕ), (∑ i, m i) = k → Reaches R e v s m 0 from H _ n rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m total
    by_cases hz : m=0
    · rw [hz]
    have pos : ∃ i, 0 < m i := by
      by_contra! empty
      exact hz (funext (fun i => Nat.le_zero.mp (empty i)))
    obtain ⟨i,hi⟩ := pos
    let w := removeCustomer m i
    have restore' : addCustomer w i=m := restore m hi
    have decrease : (∑ j, w j) < k := by
      rw [← total,← restore']
      change (∑ j, w j) < ∑ j, Function.update w i (w i+1) j
      rw [Finset.sum_update_of_mem (Finset.mem_univ i),Finset.sdiff_singleton_eq_erase,
        ← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]
      omega
    have step := drain_customer R e v s hs hv op w i
    rw [restore'] at step
    exact step.trans (ih _ decrease w rfl)

theorem unique_stationary (hs : ∀ i, 0 < s i) (hv : ∀ i, 0 < v i) (op : R.Open)
    (a : I → ℝ≥0) (ha : ∀ i, (a i:ℝ) < s i) (ht : R.Traffic e (fun i => a i*v i))
    (π : Measure (I → ℕ)) [IsProbabilityMeasure π]
    (hπ : (Uniformization.transition (events R e v s).kernel (events R e v s).speed 1).Invariant π) :
    π = jacksonLaw a s hs ha := by
  let J := events R e v s
  let : IsMarkovKernel (Uniformization.transition J.kernel J.speed 1) := inferInstanceAs (IsMarkovKernel (Uniformization.mix J.kernel _))
  exact invariant_unique_of_meet _ _ _ hπ (stationary R e a v s hs ha ht 1)
    (fun n m => ⟨0,drain R e v s hs hv op n,drain R e v s hs hv op m⟩)

/-- Given only the primitive input, service and routing data, the traffic
solution determines the offered loads and the unique network equilibrium. -/
theorem equilibrium (hs : ∀ i, 0 < s i) (hv : ∀ i, 0 < v i) (op : R.Open)
    (stable : ∀ i, ((R.solution e op i / v i:ℝ≥0):ℝ) < s i) :
    ∃! π : Measure (I → ℕ), IsProbabilityMeasure π ∧ ∀ t,
      (Uniformization.transition (events R e v s).kernel (events R e v s).speed t).Invariant π := by
  let a := fun i => R.solution e op i / v i
  have ht : R.Traffic e (fun i => a i*v i) := by
    simpa only [a,div_mul_cancel₀ _ (hv _).ne'] using R.solves op e
  refine ⟨jacksonLaw a s hs stable,⟨inferInstance,stationary R e a v s hs stable ht⟩,?_⟩
  rintro π ⟨hπ,h⟩
  exact unique_stationary R e v s hs hv op a stable ht π (h 1)

end LeanQueueingTheory.Network.Jackson

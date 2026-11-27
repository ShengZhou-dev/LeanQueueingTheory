import LeanQueueingTheory.Network.TrafficSolution
import LeanQueueingTheory.Markov.BoundedEvents

/-! # The population process of an open Jackson network

A proposal records an external arrival, an exit, or the ordered endpoints
of a routing decision. Self-routing is observable even when the queue lengths
do not change. All servers at a node share a service speed.
-/
namespace LeanQueueingTheory.Network.Jackson
open MeasureTheory ProbabilityTheory LeanQueueingTheory.Markov
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Label (I : Type*) := I ⊕ (I ⊕ I × I)

def service (servers : I → ℕ) (speed : I → ℝ≥0) (i : I) (k : ℕ) : ℝ≥0 :=
  (min k (servers i) : ℕ) * speed i

def rate (R : Routing I) (external speed : I → ℝ≥0) (servers : I → ℕ) (n : I → ℕ) : Label I → ℝ≥0
  | .inl j => external j
  | .inr (.inl i) => service servers speed i (n i) * R.exitProb i
  | .inr (.inr (i,j)) => service servers speed i (n i) * R.route i j

def move (n : I → ℕ) : Label I → (I → ℕ)
  | .inl j => addCustomer n j
  | .inr (.inl i) => removeCustomer n i
  | .inr (.inr (i,j)) => addCustomer (removeCustomer n i) j

omit [DecidableEq I] in
theorem total_rate (R : Routing I) (e v : I → ℝ≥0) (s : I → ℕ) (n : I → ℕ) :
    ∑ l, rate R e v s n l = (∑ j, e j) + ∑ i, service s v i (n i) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [rate,← Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add]
  have h : R.exitProb i + ∑ j, R.route i j = 1 := by rw [add_comm]; exact_mod_cast R.row_sum i
  rw [h,mul_one]

noncomputable def events (R : Routing I) (e v : I → ℝ≥0) (s : I → ℕ) : BoundedEvents (I → ℕ) (Label I) where
  rate := rate R e v s
  move := move
  speed := 1 + ((∑ i, e i) + ∑ i, (s i:ℝ≥0)*v i)
  positive := by positivity
  bound n := by
    rw [total_rate]
    apply le_trans _ (le_add_self)
    simp only [service]
    gcongr with i
    exact Nat.min_le_right ..

omit [Fintype I] in
theorem remove_add (n : I → ℕ) (i : I) : removeCustomer (addCustomer n i) i = n := by
  ext j
  by_cases h : j=i <;> simp [addCustomer,removeCustomer,Function.update,h]

private theorem sum_add_predecessor (p : (I → ℕ) → ℝ≥0∞)
    (n : I → ℕ) (j : I) :
    (∑' m, if addCustomer m j = n then p m else 0) =
      if 0 < n j then p (removeCustomer n j) else 0 := by
  classical
  by_cases hn : 0 < n j
  · rw [if_pos hn,tsum_eq_single (removeCustomer n j),if_pos (restore n hn)]
    intro m hm
    apply if_neg
    intro h
    exact hm ((remove_add m j).symm.trans (congrArg (fun k => removeCustomer k j) h))
  · rw [if_neg hn]
    apply ENNReal.tsum_eq_zero.mpr
    intro m
    apply if_neg
    intro h
    exact hn (h ▸ show 0 < addCustomer m j j by simp [addCustomer])

private theorem sum_service_predecessor (p : (I → ℕ) → ℝ≥0∞) (s : I → ℕ) (v : I → ℝ≥0)
    (g : (I → ℕ) → (I → ℕ)) (n : I → ℕ) (i : I) :
    (∑' k, if g (removeCustomer k i) = n then p k * (service s v i (k i):ℝ≥0∞) else 0) =
      ∑' m, if g m = n then p (addCustomer m i) * (service s v i (m i+1):ℝ≥0∞) else 0 := by
  classical
  let f := fun k : I → ℕ => if g (removeCustomer k i) = n then p k * (service s v i (k i):ℝ≥0∞) else 0
  have inj : Function.Injective (fun m : I → ℕ => addCustomer m i) :=
    (show Function.LeftInverse (fun k => removeCustomer k i) (fun m => addCustomer m i) from fun m => remove_add m i).injective
  have outside : ∀ k ∉ Set.range (fun m : I → ℕ => addCustomer m i), f k = 0 := by
    intro k hk
    have hz : k i = 0 := by
      by_contra! hn
      exact hk ⟨_,restore k (Nat.pos_of_ne_zero hn)⟩
    simp [f,service,hz]
  calc
    _ = ∑' m, f (addCustomer m i) := (inj.tsum_eq (f := f) (fun k hk => by by_contra h; exact hk (outside k h))).symm
    _ = _ := by
      simp only [f,remove_add]
      simp only [addCustomer,Function.update_self]

theorem neighbor (a v : I → ℝ≥0) (s : I → ℕ) (hs : ∀ i, 0 < s i) (ha : ∀ i, (a i:ℝ)<s i)
    (n : I → ℕ) (i : I) :
    jacksonLaw a s hs ha {addCustomer n i} * (service s v i (n i+1):ℝ≥0∞) =
      jacksonLaw a s hs ha {n} * ((a i * v i : ℝ≥0):ℝ≥0∞) := by
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.coe_ne_top)
    (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.coe_ne_top)).mp
  simp only [ENNReal.toReal_mul,← measureReal_def,jackson_mass,ENNReal.coe_toReal]
  apply product_step _ (fun i k => (service s v i k:ℝ)) (fun i => a i*v i)
  intro j k
  let r := Queue.MultiServer.rates (a j) (s j) (hs j) none
  change r.mass (k+1)*(↑(min (k+1) (s j))*(v j:ℝ)) = r.mass k*((a j:ℝ)*v j)
  rw [← mul_assoc,← mul_assoc]
  exact congrArg (· * (v j:ℝ)) (r.mass_balance.detailedBalance k).symm


variable (R : Routing I) (e a v : I → ℝ≥0) (s : I → ℕ)
    (hs : ∀ i, 0 < s i) (ha : ∀ i, (a i:ℝ) < s i)

theorem arrival_flux (n : I → ℕ) (j : I) :
    (events R e v s).incoming (jacksonLaw a s hs ha) n (.inl j) =
      if 0 < n j then jacksonLaw a s hs ha {removeCustomer n j} * e j else 0 :=
  sum_add_predecessor (fun k => jacksonLaw a s hs ha {k} * (e j:ℝ≥0∞)) n j

private theorem service_flux (g : (I → ℕ) → (I → ℕ)) (n : I → ℕ) (i : I) (r : ℝ≥0) :
    (∑' k, if g (removeCustomer k i) = n then jacksonLaw a s hs ha {k} *
      ((service s v i (k i) * r : ℝ≥0):ℝ≥0∞) else 0) =
    ∑' m, if g m = n then jacksonLaw a s hs ha {m} * ((a i * v i * r : ℝ≥0):ℝ≥0∞) else 0 := by
  have hr (u y z : ℝ≥0∞) : u * (y*z) = (u*z)*y := by ac_rfl
  simp only [ENNReal.coe_mul,hr _ _ (r:ℝ≥0∞)]
  rw [sum_service_predecessor (fun k => jacksonLaw a s hs ha {k} * r) s v g n i]
  apply tsum_congr
  intro m
  rw [mul_right_comm _ (r:ℝ≥0∞),neighbor]
  simp only [ENNReal.coe_mul]
  ac_rfl

/-- A routed customer has left its source before the receiving queue is
observed. The law of all remaining customers factors from its route. -/
theorem departure_remainder (n : I → ℕ) (i : I) (r : ℝ≥0) :
    (∑' k, if removeCustomer k i = n then jacksonLaw a s hs ha {k} *
      ((service s v i (k i)*r:ℝ≥0):ℝ≥0∞) else 0) =
      jacksonLaw a s hs ha {n} * ((a i*v i*r:ℝ≥0):ℝ≥0∞) := by
  have h := service_flux a v s hs ha id n i r
  simpa only [id_eq,tsum_ite_eq] using h

theorem exit_flux (n : I → ℕ) (i : I) :
    (events R e v s).incoming (jacksonLaw a s hs ha) n (.inr (.inl i)) =
      jacksonLaw a s hs ha {n} * ((a i*v i*R.exitProb i:ℝ≥0):ℝ≥0∞) := by
  change (∑' k, if id (removeCustomer k i) = n then jacksonLaw a s hs ha {k} * ((service s v i (k i)*R.exitProb i:ℝ≥0):ℝ≥0∞) else 0) = _
  rw [service_flux a v s hs ha id n i (R.exitProb i)]
  simp [tsum_ite_eq]

theorem routed_flux (n : I → ℕ) (i j : I) :
    (events R e v s).incoming (jacksonLaw a s hs ha) n (.inr (.inr (i,j))) =
      if 0 < n j then jacksonLaw a s hs ha {removeCustomer n j} * ((a i*v i*R.route i j:ℝ≥0):ℝ≥0∞) else 0 := by
  change (∑' k, if (fun z => addCustomer z j) (removeCustomer k i) = n then jacksonLaw a s hs ha {k} * ((service s v i (k i)*R.route i j:ℝ≥0):ℝ≥0∞) else 0) = _
  rw [service_flux a v s hs ha (fun m => addCustomer m j) n i (R.route i j)]
  exact sum_add_predecessor _ n j

theorem flux_balance (ht : R.Traffic e (fun i => a i*v i)) (n : I → ℕ) :
    ∑ l, (events R e v s).incoming (jacksonLaw a s hs ha) n l =
      jacksonLaw a s hs ha {n} * ∑ l, ((events R e v s).rate n l:ℝ≥0∞) := by
  let p := fun m : I → ℕ => jacksonLaw a s hs ha {m}
  have ext : (∑ i, a i*v i*R.exitProb i) = ∑ i, e i := by exact_mod_cast R.exit_flow ht
  have traffic (j : I) : e j + ∑ i, a i*v i*R.route i j = a j*v j := by exact_mod_cast (ht j).symm
  have dest (j : I) :
      (if 0 < n j then p (removeCustomer n j)*e j else 0) +
      (∑ i, if 0 < n j then p (removeCustomer n j)*((a i*v i*R.route i j:ℝ≥0):ℝ≥0∞) else 0) =
      p n*(service s v j (n j):ℝ≥0∞) := by
    by_cases hj : 0 < n j
    · simp only [if_pos hj,← Finset.mul_sum,← mul_add,← ENNReal.ofNNReal_finsetSum,← ENNReal.coe_add,traffic]
      have h := neighbor a v s hs ha (removeCustomer n j) j
      rw [restore n hj,show removeCustomer n j j + 1 = n j by simp [removeCustomer,Nat.sub_add_cancel hj]] at h
      exact h.symm
    · simp [show n j=0 from Nat.eq_zero_of_not_pos hj,service]
  rw [← ENNReal.ofNNReal_finsetSum,show ∑ l, (events R e v s).rate n l = _ from total_rate R e v s n]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [arrival_flux,exit_flux,routed_flux]
  change _ = p n * _
  rw [← Finset.mul_sum,← ENNReal.ofNNReal_finsetSum,ext,Finset.sum_comm (f := fun i j =>
    if 0 < n j then p (removeCustomer n j)*((a i*v i*R.route i j:ℝ≥0):ℝ≥0∞) else 0)]
  rw [add_left_comm,← Finset.sum_add_distrib]
  change p n * _ + _ = _
  change p n * _ + (∑ j, ((if 0 < n j then p (removeCustomer n j)*e j else 0) +
      ∑ i, if 0 < n j then p (removeCustomer n j)*((a i*v i*R.route i j:ℝ≥0):ℝ≥0∞) else 0)) = _
  simp_rw [dest]
  rw [← Finset.mul_sum,← mul_add,← ENNReal.ofNNReal_finsetSum,← ENNReal.coe_add]

theorem stationary (ht : R.Traffic e (fun i => a i*v i)) (t : ℝ≥0) :
    (Uniformization.transition (events R e v s).kernel (events R e v s).speed t).Invariant
      (jacksonLaw a s hs ha) :=
  (events R e v s).stationary _ (flux_balance R e a v s hs ha ht) t

end LeanQueueingTheory.Network.Jackson

import LeanQueueingTheory.Network.SignalProduct

/-! # Routing mixtures and the one-node batch counterexample -/
namespace LeanQueueingTheory.Network.Signals
open MeasureTheory ProbabilityTheory Set NegativeCustomers
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (q : I → MM1.Rates)

theorem mixture_response {J : Type*} [Fintype J] (p : PMF J) (marks : J → PMF (List (Action I)))
    (c : J → I → ℝ) (hc : ∀ j, Represents q (response (marks j)) (c j)) :
    Represents q (response (p.bind marks)) (fun i => ∑ j, (p j).toReal * c j i) := by
  let w := fun j => (p j).toNNReal
  have weights : ∑ j, (w j:ℝ) = 1 := by
    change (∑ j, (p j).toReal) = 1
    rw [←ENNReal.toReal_sum (fun j _ => p.apply_ne_top j)]
    have total := p.tsum_coe
    rw [tsum_fintype] at total
    rw [total,ENNReal.toReal_one]
  have mix (n : I → ℕ) : response (p.bind marks) n = ∑ j, w j • response (marks j) n := by
    ext S hS
    change ((p.bind marks).map (itinerary n)).toMeasure S = _
    rw [PMF.map_bind,PMF.toMeasure_bind_apply _ _ _ hS,tsum_fintype,Measure.finsetSum_apply]
    simp only [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,w,
      ENNReal.coe_toNNReal (p.apply_ne_top _)]
    rfl
  intro f bound
  have row (n : I → ℕ) : actionMean (response (p.bind marks)) f n =
      ∑ j, (w j:ℝ)*actionMean (response (marks j)) f n := by
    unfold actionMean; rw [mix, integral_finsetSum_measure]
    · simp [integral_smul_nnreal_measure,NNReal.smul_def]
    · intro j _
      exact Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ bound)
  let m := ∫ n, f n ∂law q
  have hm : (∑ j, (w j:ℝ)*m)=m := by rw [←Finset.sum_mul,weights,one_mul]
  have hi (j) : Integrable (actionMean (response (marks j)) f) (law q) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun _ => bound_mean _ _ Measurable.of_discrete bound)
  simp_rw [row]
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul _)]
  simp_rw [integral_const_mul]
  change (∑ j, (w j:ℝ)*_)-m = _
  rw [←hm,←Finset.sum_sub_distrib]
  simp_rw [←mul_sub,show ∀ j, (∫ n, actionMean (response (marks j)) f n ∂law q)-m =
    ∑ i, c j i * delta q i f from fun j => hc j f bound,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul,mul_assoc]; rfl

theorem batch_response (i : I) (sizes : PMF ℕ) :
    Represents q (response (sizes.map fun k => [.remove i k]))
      (basis i (-(∫ k, removalFactor (q i).rho k ∂sizes.toMeasure))) := by
  rw [encoded_response]
  exact random_removal q i sizes

theorem trigger_response [MeasurableSpace I] [MeasurableSingletonClass I] (i : I) (route : PMF I) :
    Represents q (response (route.map fun j => [.trigger i j]))
      (fun j => (q i).rho*(route j).toReal - basis i (q i).rho j) := by
  rw [encoded_response]
  exact random_trigger q i route

theorem reset_response (i : I) :
    Represents q (response ((MM1.distribution (q i)).toPMF.map fun k => [.reset i k]))
      (basis i (q i).rho) := by
  rw [encoded_response]
  exact random_reset q i

def clockEquiv : Clock I ≃ I ⊕ (I ⊕ I) where
  toFun | .positive i => .inl i | .signal i => .inr (.inl i) | .service i => .inr (.inr i)
  invFun | .inl i => .positive i | .inr (.inl i) => .signal i | .inr (.inr i) => .service i
  left_inv c := by cases c <;> rfl
  right_inv c := by rcases c with i|i|i <;> rfl

theorem Model.traffic_equations (M : Model I) (a o : I → I → ℝ) (j : I) :
    M.traffic q a o j = (M.rate (.positive j):ℝ) +
      (∑ i, (M.rate (.signal i):ℝ) * a i j) +
      ∑ i, (M.rate (.service i):ℝ)*(q i).rho*(o i j - basis i 1 j) := by
  unfold Model.traffic
  rw [←Equiv.sum_comp (clockEquiv (I := I)).symm]
  simp [Fintype.sum_sum_type,clockEquiv,Model.coefficient,basis,mul_ite,add_assoc,mul_assoc]

/-- External arrivals, service completions and size-k removals each ring at rate one.
A service completion leaves the network. -/
noncomputable def batchExample (k : ℕ) : Model Unit where
  rate _ := 1
  signalMarks _ := (PMF.pure k).map fun l => [.remove () l]
  completionMarks _ := PMF.pure []

theorem batch_stationary_iff (r : MM1.Rates) (k : ℕ) :
    (batchExample k).kernel.Invariant (law (fun _ => r)) ↔
      1 = r.rho + removalFactor r.rho k := by
  let q : Unit → MM1.Rates := fun _ => r
  let a : Unit → Unit → ℝ := fun i => basis i (-removalFactor r.rho k)
  let o : Unit → Unit → ℝ := fun _ _ => 0
  have ha (i : Unit) : Represents q (response ((batchExample k).signalMarks i)) (a i) := by
    cases i
    simpa [q,a,batchExample,PMF.toMeasure_pure] using batch_response q () (PMF.pure k)
  have ho (i : Unit) : Represents q (response ((batchExample k).completionMarks i)) (o i) := no_response q
  rw [show law (fun _ : Unit => r)=law q from rfl,Model.product_iff _ q a o ha ho]
  simp [Model.traffic_equations,batchExample,q,a,o,basis]; constructor <;> intro h <;> linarith

/-- The printed single-removal traffic solution has load one half.
With batch size two the three independent unit-rate clocks do not preserve it. -/
theorem printed_batch_counterexample :
    let r : MM1.Rates := ⟨1,2,by norm_num,by norm_num,by norm_num⟩
    (batchExample 1).kernel.Invariant (law (fun _ => r)) ∧
    ¬(batchExample 2).kernel.Invariant (law (fun _ => r)) := by
  dsimp only
  simp only [batch_stationary_iff,removalFactor,Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num [MM1.Rates.rho]

/-- At unit rates and removal size two the corrected fixed point is unique. -/
theorem corrected_batch_two (r : MM1.Rates) :
    (batchExample 2).kernel.Invariant (law (fun _ => r)) ↔ r.rho = Real.sqrt 2-1 := by
  rw [batch_stationary_iff]
  have root := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have pos := r.rho_nonneg
  have sq := Real.sqrt_nonneg (2:ℝ)
  norm_num [removalFactor,Finset.sum_range_succ]
  constructor
  · intro h
    have e : (r.rho+1-Real.sqrt 2)*(r.rho+1+Real.sqrt 2)=0 := by nlinarith
    rcases mul_eq_zero.mp e with e|e <;> linarith
  · intro h; rw [h]; nlinarith

/-- A closed node routing each completion back to itself preserves every load.
An open exit node with two unit arrivals per unit service has no stable product. -/
noncomputable def oneNode (closed : Bool) : Model Unit where
  rate | .positive _ => if closed then 0 else 2 | .signal _ => 0 | .service _ => 1
  signalMarks _ := PMF.pure []
  completionMarks _ := if closed then PMF.pure [.arrive ()] else PMF.pure []

theorem closed_or_overloaded (r : MM1.Rates) :
    (oneNode true).kernel.Invariant (law (fun _ => r)) ∧
    ¬(oneNode false).kernel.Invariant (law (fun _ => r)) := by
  let q : Unit → MM1.Rates := fun _ => r
  let z : Unit → Unit → ℝ := fun _ _ => 0
  have h (b : Bool) (i : Unit) : Represents q (response ((oneNode b).signalMarks i)) (z i) := no_response q
  have hc (i : Unit) : Represents q (response ((oneNode true).completionMarks i)) (basis () 1) :=
    arrival_response q ()
  have ho (i : Unit) : Represents q (response ((oneNode false).completionMarks i)) (z i) := no_response q
  rw [show law (fun _ : Unit => r) = law q from rfl,Model.product_iff _ q z _ (h true) hc,
    Model.product_iff _ q z z (h false) ho]
  have lt := r.rho_lt_one
  simp [Model.traffic_equations,oneNode,q,z,basis]; linarith

end LeanQueueingTheory.Network.Signals

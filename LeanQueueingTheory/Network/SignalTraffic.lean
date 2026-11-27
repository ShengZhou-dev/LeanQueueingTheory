import LeanQueueingTheory.Network.RandomSignals

/-! # From marked service and signal clocks to the network traffic equations -/
namespace LeanQueueingTheory.Network.Signals
open MeasureTheory ProbabilityTheory Set NegativeCustomers Markov
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def response (p : PMF (List (Action I))) := markKernel p itinerary

instance (p : PMF (List (Action I))) : IsMarkovKernel (response p) :=
  inferInstanceAs (IsMarkovKernel (markKernel p itinerary))

theorem encoded_response {J : Type*} (p : PMF J) (marks : J → List (Action I)) :
    response (p.map marks) = markKernel p (fun n j => itinerary n (marks j)) := by
  ext n : 1
  change ((p.map marks).map _).toMeasure = _
  rw [PMF.map_comp]
  rfl

theorem no_response (q : I → MM1.Rates) :
    Represents q (response (PMF.pure [])) (fun _ => 0) := by
  intro f _
  have h (n : I → ℕ) : actionMean (response (PMF.pure [])) f n = f n := by
    simp [actionMean,response,markKernel,PMF.pure_map,PMF.toMeasure_pure,itinerary]
  simp [h]

theorem arrival_response (q : I → MM1.Rates) (i : I) :
    Represents q (response (PMF.pure [.arrive i])) (basis i 1) := by
  intro f _
  have h (n : I → ℕ) : actionMean (response (PMF.pure [.arrive i])) f n = f (addCustomer n i) := by
    simp [actionMean,response,markKernel,PMF.pure_map,PMF.toMeasure_pure,itinerary,applyAction]
  rw [at_basis,one_mul]; simp only [h,delta]

namespace Model
variable (M : Model I) (q : I → MM1.Rates)

noncomputable def weightOf (c : Option (Clock I)) := M.selection.intensity () c / M.selection.speed

omit [DecidableEq I] in
theorem weight_sum : ∑ c, (M.weightOf c : ℝ) = 1 := by
  simp only [weightOf,NNReal.coe_div,←Finset.sum_div,←NNReal.coe_sum,M.selection.total,
    div_self (NNReal.coe_ne_zero.mpr M.selection.positive.ne')]

noncomputable def labelMean (c : Option (Clock I)) (f : (I → ℕ) → ℝ) (n : I → ℕ) :=
  ∫ m, f m ∂(M.choice n c).toMeasure

theorem row_mixture (n : I → ℕ) :
    M.kernel n = ∑ c, M.weightOf c • (M.choice n c).toMeasure := by
  ext s hs
  change ((M.selection.labels ()).bind (M.choice n)).toMeasure s = _
  rw [PMF.toMeasure_bind_apply _ _ _ hs,tsum_fintype,Measure.finsetSum_apply]
  rfl

theorem row_mean (f : (I → ℕ) → ℝ) (bound : ∀ n, ‖f n‖ ≤ 1) (n : I → ℕ) :
    actionMean M.kernel f n = ∑ c, (M.weightOf c : ℝ)*M.labelMean c f n := by
  unfold actionMean
  rw [row_mixture, integral_finsetSum_measure]
  · simp [integral_smul_nnreal_measure,labelMean,NNReal.smul_def]
  · intro c _
    exact Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ bound)

noncomputable def coefficient (a o : I → I → ℝ) : Clock I → I → ℝ
  | .positive i => basis i 1
  | .signal i => a i
  | .service i => fun j => (q i).rho*(o i j-basis i 1 j)

noncomputable def traffic (a o : I → I → ℝ) (j : I) :=
  ∑ c, (M.rate c : ℝ) * coefficient q a o c j

theorem service_effect (i : I) (f : (I → ℕ) → ℝ) (bound : ∀ n, ‖f n‖ ≤ 1) :
    (∫ n, M.labelMean (some (.service i)) f n ∂law q)-(∫ n, f n ∂law q) =
      (q i).rho*((∫ n, actionMean (response (M.completionMarks i)) f n ∂law q)-
      (∫ n, f n ∂law q)-delta q i f) := by
  let g := actionMean (response (M.completionMarks i)) f
  have gb (n) : ‖g n‖ ≤ 1 := bound_mean _ _ Measurable.of_discrete bound
  have ib (h : (I → ℕ) → ℝ) (b : ∀ n, ‖h n‖ ≤ 1) : Integrable h (law q) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ b)
  have hb (n) : ‖M.labelMean (some (.service i)) f n‖ ≤ 1 :=
    bound_mean _ _ Measurable.of_discrete bound
  have d (n) : M.labelMean (some (.service i)) f n-f n =
      (occupied i).indicator (fun m => g (removeCustomer m i)-f m) n := by
    by_cases h : n i=0
    · simp [labelMean,choice,h,occupied,PMF.toMeasure_pure]
    · rw [Set.indicator_of_mem (show n ∈ occupied i from Nat.pos_of_ne_zero h)]
      simp only [labelMean,choice,if_neg h]; rfl
  rw [←integral_sub (ib _ hb) (ib _ bound)]
  simp_rw [d]
  rw [integral_indicator MeasurableSet.of_discrete,occupied_integral]
  simp only [Jackson.remove_add]
  rw [integral_sub (ib _ gb) (ib _ (fun _ => bound _))]
  unfold delta; dsimp only [g]; ring

theorem clock_effect (a o : I → I → ℝ)
    (hA : ∀ i, Represents q (response (M.signalMarks i)) (a i))
    (hO : ∀ i, Represents q (response (M.completionMarks i)) (o i))
    (f : (I → ℕ) → ℝ) (bound : ∀ n, ‖f n‖ ≤ 1) (c : Clock I) :
    (∫ n, M.labelMean (some c) f n ∂law q)-(∫ n, f n ∂law q) =
      ∑ j, coefficient q a o c j*delta q j f := by
  cases c with
  | positive i =>
    rw [coefficient,at_basis,one_mul]
    simp [labelMean,choice,PMF.toMeasure_pure,delta]
  | signal i => exact hA i f bound
  | service i =>
    rw [service_effect M q i f bound,hO i f bound]
    simp only [coefficient,sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,at_basis,one_mul]

theorem traffic_effect (a o : I → I → ℝ)
    (hA : ∀ i, Represents q (response (M.signalMarks i)) (a i))
    (hO : ∀ i, Represents q (response (M.completionMarks i)) (o i))
    (f : (I → ℕ) → ℝ) (bound : ∀ n, ‖f n‖ ≤ 1) :
    (M.selection.speed:ℝ)*((∫ n, actionMean M.kernel f n ∂law q)-(∫ n, f n ∂law q)) =
      ∑ j, M.traffic q a o j * delta q j f := by
  let m := ∫ n, f n ∂law q
  have hi (c) : Integrable (M.labelMean c f) (law q) := Integrable.of_bound
    Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun _ =>
      bound_mean _ _ Measurable.of_discrete bound)
  have msum : (∑ c, (M.weightOf c : ℝ)*m)=m := by rw [←Finset.sum_mul,weight_sum,one_mul]
  simp_rw [M.row_mean f bound]
  rw [integral_finsetSum _ (fun c _ => (hi c).const_mul _)]
  simp_rw [integral_const_mul]
  change (M.selection.speed:ℝ)*((∑ c, (M.weightOf c:ℝ)*_)-m) = _
  rw [←msum,←Finset.sum_sub_distrib]
  simp only [←mul_sub]
  rw [Fintype.sum_option]
  have idle : M.labelMean none f = f := by ext n; simp [labelMean,choice,PMF.toMeasure_pure]
  simp only [idle,show (∫ n, f n ∂law q)-m=0 from sub_self _,mul_zero,zero_add]
  simp_rw [show ∀ c, (∫ n, M.labelMean (some c) f n ∂law q)-m =
    ∑ j, coefficient q a o c j*delta q j f from M.clock_effect q a o hA hO f bound]
  rw [Finset.mul_sum]
  have sc (c : Clock I) : (M.selection.speed:ℝ)*M.weightOf (some c) = M.rate c := by
    change (M.selection.speed:ℝ)*((M.rate c/M.selection.speed:ℝ≥0):ℝ)=_
    rw [NNReal.coe_div,mul_comm,div_mul_cancel₀ _ (NNReal.coe_ne_zero.mpr M.selection.positive.ne')]
  simp_rw [←mul_assoc,sc,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [traffic,Finset.sum_mul,mul_assoc]

end Model
end LeanQueueingTheory.Network.Signals

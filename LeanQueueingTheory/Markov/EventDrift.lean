import LeanQueueingTheory.Markov.GeometricDrift
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Generator tests and stationary laws for bounded labeled jump rates -/
namespace LeanQueueingTheory.Markov.BoundedEvents
open ProbabilityTheory MeasureTheory Set
open scoped ENNReal NNReal
variable {E L : Type*} [Fintype L] [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
variable (J : BoundedEvents E L)

noncomputable def generator (f : E → ℝ) (i : E) :=
  ∑ l, (J.rate i l:ℝ)*(f (J.move i l)-f i)

noncomputable def mean (f : E → ℝ) (i : E) :=
  ∑ l, (J.intensity i l:ℝ)*f (J.target i l)/(J.speed:ℝ)

omit [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] in
theorem mean_generator (f : E → ℝ) (i : E) : (J.speed:ℝ)*(J.mean f i-f i)=J.generator f i := by
  have speed : (J.speed:ℝ) ≠ 0 := (show (0:ℝ)<J.speed from J.positive).ne'
  have tot := congrArg NNReal.toReal (J.total i)
  simp only [Fintype.sum_option,NNReal.coe_add,NNReal.coe_sum,intensity] at tot
  rw [mean,←Finset.sum_div,mul_sub,mul_div_cancel₀ _ speed,Fintype.sum_option,generator]
  simp only [intensity,target,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  linear_combination f i * tot

omit [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] in
theorem mean_nonneg (V : E → ℝ≥0) (i : E) : 0 ≤ J.mean (fun j => (V j:ℝ)) i :=
  Finset.sum_nonneg (fun _ _ => by positivity)

noncomputable def meanNN (V : E → ℝ≥0) (i : E) : ℝ≥0 :=
  ⟨J.mean (fun j => (V j:ℝ)) i,J.mean_nonneg V i⟩

theorem expected (V : E → ℝ≥0) (i : E) :
    ∫⁻ j,(V j:ℝ≥0∞) ∂J.kernel i = (J.meanNN V i:ℝ≥0∞) := by
  classical
  let : MeasurableSpace (Option L) := ⊤
  let : MeasurableSingletonClass (Option L) := ⟨fun _ => trivial⟩
  change (∫⁻ j,_ ∂((J.labels i).map (J.target i)).toMeasure) = _
  rw [←PMF.toMeasure_map _ _ Measurable.of_discrete,lintegral_map Measurable.of_discrete Measurable.of_discrete,
    lintegral_countable',tsum_fintype]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change ∑ l, (V (J.target i l):ℝ≥0∞)*((J.intensity i l/J.speed:ℝ≥0):ℝ≥0∞) = _
  simp only [←ENNReal.coe_mul,←ENNReal.ofNNReal_finsetSum,ENNReal.coe_inj]
  apply NNReal.eq
  simp only [NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_div,meanNN,mean]
  apply Finset.sum_congr rfl; intro l _; ring

/-- A negative geometric drift away from a finite set gives a genuine
invariant probability for every elapsed time and a summable bound on its atoms. -/
theorem geometric_stationary (o : E) (V : E → ℝ≥0) (pos : ∀ i,0<V i)
    (summ : Summable (fun i => (V i:ℝ)⁻¹)) (bad : Finset E) (ε : ℝ) (hε : 0<ε)
    (outside : ∀ i ∉ bad, J.generator (fun j => (V j:ℝ)) i ≤ -ε*(V i:ℝ)) :
    ∃ (π : Measure E) (M : ℝ≥0), IsProbabilityMeasure π ∧ J.kernel.Invariant π ∧
      (∀ t, (Uniformization.transition J.kernel J.speed t).Invariant π) ∧ ∀ i, π.real {i} ≤ (M:ℝ)/(V i:ℝ) := by
  classical
  let d := min ε ((J.speed:ℝ)/2)
  have hs : (0:ℝ)<J.speed := J.positive
  have hd : 0<d := lt_min hε (by positivity)
  have hds : d ≤ (J.speed:ℝ) := (min_le_right ..).trans (by linarith)
  let q : ℝ≥0 := ⟨1-d/(J.speed:ℝ),sub_nonneg.mpr ((div_le_one hs).mpr hds)⟩
  have small : (q:ℝ)<1 := by change 1-d/(J.speed:ℝ)<1; linarith only [div_pos hd hs]
  let B := ∑ i ∈ bad,J.meanNN V i
  let M := V o + B/(1-q)
  have hq : q<1 := small
  have hm : q*M+B≤M := by
    change (q:ℝ)*(M:ℝ)+B≤(M:ℝ)
    have eq : (B:ℝ)/(1-(q:ℝ))*(1-q)=B := div_mul_cancel₀ _ (sub_pos.mpr small).ne'
    simp only [M,NNReal.coe_add,NNReal.coe_div,NNReal.coe_sub hq.le,NNReal.coe_one]
    nlinarith only [eq,mul_nonneg (sub_pos.mpr small).le (V o).coe_nonneg]
  obtain ⟨π,hπ,inv,tail⟩ := StationaryLimit.invariant_of_drift J.kernel o V pos summ q B M
    (le_add_right le_rfl) hm (fun i => by
      rw [J.expected,ENNReal.coe_le_coe]
      by_cases hi : i∈bad
      · exact (Finset.single_le_sum (f := J.meanNN V) (fun _ _ => zero_le) hi).trans (le_add_left le_rfl)
      · have a := J.mean_generator (fun j => (V j:ℝ)) i
        have b := outside i hi
        have c := mul_le_mul_of_nonneg_right (min_le_left ε ((J.speed:ℝ)/2)) (V i).coe_nonneg
        have eq := div_mul_cancel₀ d hs.ne'
        suffices J.meanNN V i ≤ q*V i from this.trans (le_add_right le_rfl)
        change J.mean (fun j => (V j:ℝ)) i ≤ (1-d/(J.speed:ℝ))*(V i:ℝ)
        apply (mul_le_mul_iff_right₀ hs).mp
        nlinarith only [a,b,c,congrArg (· * (V i:ℝ)) eq])
  exact ⟨π,M,hπ,inv,fun t => Uniformization.invariant _ inv _,tail⟩

end LeanQueueingTheory.Markov.BoundedEvents

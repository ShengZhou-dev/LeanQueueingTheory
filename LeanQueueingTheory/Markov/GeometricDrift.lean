import LeanQueueingTheory.Markov.StationaryLimit
import LeanQueueingTheory.Markov.BoundedEvents

/-! # Existence of an invariant probability from a geometric drift estimate -/
namespace LeanQueueingTheory.Markov.StationaryLimit
open ProbabilityTheory MeasureTheory Set
open scoped ENNReal NNReal
variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]

theorem atom_total (π : Measure E) [IsProbabilityMeasure π] : HasSum (fun i : E => π.real {i}) 1 := by
  have h := lintegral_countable' (μ := π) (f := fun _ : E => (1:ℝ≥0∞))
  simp only [lintegral_const,measure_univ,mul_one,one_mul] at h
  have fin : (∑' i : E, π {i})≠⊤ := by rw [←h]; simp
  apply (ENNReal.summable_toReal fin).hasSum_iff.mpr
  simp only [←ENNReal.tsum_toReal_eq (fun _ => measure_ne_top π _),←h,ENNReal.toReal_one]

variable (K : Kernel E E) [IsMarkovKernel K]

theorem composition_atoms (π : Measure E) [IsProbabilityMeasure π] (j : E) :
    HasSum (fun i => π.real {i}*(K i).real {j}) ((K ∘ₘ π).real {j}) := by
  have h : (K ∘ₘ π) {j}=∑' i : E, K i {j}*π {i} := by
    rw [Measure.bind_apply (measurableSet_singleton _) K.aemeasurable,lintegral_countable']
  have finite := h ▸ measure_ne_top (K ∘ₘ π) {j}
  have hs := (ENNReal.summable_toReal finite).hasSum
  rw [←ENNReal.tsum_toReal_eq (fun i => ENNReal.mul_ne_top (measure_ne_top (K i) _) (measure_ne_top π _)),←h] at hs
  simpa only [ENNReal.toReal_mul,mul_comm,measureReal_def] using hs

theorem measure_of_balance (w : E → ℝ) (hw : ∀ i,0≤w i) (hm : HasSum w 1)
    (inv : ∀ j,HasSum (fun i => w i*(K i).real {j}) (w j)) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ K.Invariant π ∧ ∀ i, π.real {i}=w i := by
  let W : PMF E := ⟨fun i => ENNReal.ofReal (w i),ENNReal.summable.hasSum_iff.mpr (by
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun i => hw i) hm.summable,hm.tsum_eq,ENNReal.ofReal_one])⟩
  have singleton (i : E) : W.toMeasure.real {i}=w i := by
    rw [measureReal_def,PMF.toMeasure_apply_singleton _ i (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (hw i)
  refine ⟨W.toMeasure,inferInstance,?_,singleton⟩
  apply Measure.ext_of_singleton; intro j
  have h := composition_atoms K W.toMeasure j
  simp_rw [singleton] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ((h.unique (inv j)).trans (singleton j).symm)

/-- The drift bound controls every time marginal, including on an infinite state space.
The resulting stationary singleton probabilities retain the same tail envelope. -/
theorem invariant_of_drift (o : E) (V : E → ℝ≥0) (pos : ∀ i,0<V i)
    (summ : Summable (fun i => ((V i:ℝ)⁻¹))) (q B M : ℝ≥0) (initial : V o ≤ M)
    (stable : q*M+B≤M) (drift : ∀ i, ∫⁻ j,(V j:ℝ≥0∞) ∂K i ≤ ((q*V i+B:ℝ≥0):ℝ≥0∞)) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ K.Invariant π ∧ ∀ i, π.real {i} ≤ (M:ℝ)/(V i:ℝ) := by
  classical
  let μ (n : ℕ) := (K^n) o
  let prob (n : ℕ) : IsProbabilityMeasure (μ n) := (Uniformization.pow_markov K n).isProbabilityMeasure o
  have moment (n : ℕ) : (∫⁻ i,(V i:ℝ≥0∞) ∂μ n) ≤ (M:ℝ≥0∞) := by
    induction n with
    | zero =>
      change (∫⁻ i,(V i:ℝ≥0∞) ∂Measure.dirac o) ≤ _
      simpa using initial
    | succ n ih =>
      change (∫⁻ i,(V i:ℝ≥0∞) ∂(K^(n+1)) o) ≤ _
      rw [pow_succ']
      change (∫⁻ i,(V i:ℝ≥0∞) ∂(K ∘ₖ (K^n)) o) ≤ _
      rw [Kernel.lintegral_comp _ _ _ Measurable.of_discrete]
      calc
        _ ≤ ∫⁻ i, ((q*V i+B:ℝ≥0):ℝ≥0∞) ∂μ n := lintegral_mono drift
        _ = (q:ℝ≥0∞)*(∫⁻ i,(V i:ℝ≥0∞) ∂μ n)+B := by
          simp only [ENNReal.coe_add,ENNReal.coe_mul,lintegral_add_left Measurable.of_discrete,
            lintegral_const_mul _ Measurable.of_discrete,lintegral_const,measure_univ,mul_one]
        _ ≤ (q:ℝ≥0∞)*M+B := by gcongr
        _ ≤ _ := ENNReal.coe_le_coe.mpr stable
  let p (n : ℕ) (i : E) := (μ n).real {i}
  have bound (n : ℕ) (i : E) : p n i ≤ (M:ℝ)*(V i:ℝ)⁻¹ := by
    rw [←div_eq_mul_inv]; apply (le_div_iff₀ (show (0:ℝ)<V i from pos i)).mpr
    have h := moment n
    rw [lintegral_countable'] at h
    have t := ENNReal.toReal_mono ENNReal.coe_ne_top ((ENNReal.le_tsum i).trans h)
    simpa only [p,measureReal_def,ENNReal.toReal_mul,ENNReal.coe_toReal,mul_comm] using t
  have step (n : ℕ) (j : E) : HasSum (fun i => p n i*(K i).real {j}) (p (n+1) j) := by
    change HasSum _ (((K^(n+1)) o).real {j})
    rw [pow_succ']; exact composition_atoms K (μ n) j
  obtain ⟨w,hw,hm,inv⟩ := dominated_chain p (fun i j => (K i).real {j}) (fun _ _ => measureReal_nonneg)
    (fun n => atom_total (μ n)) (fun i j => ⟨measureReal_nonneg,measureReal_le_one⟩) step _ (summ.mul_left _) bound
  obtain ⟨π,hπ,hK,h⟩ := measure_of_balance K w (fun i => (hw i).1) hm inv
  exact ⟨π,hπ,hK,fun i => by rw [h,div_eq_mul_inv]; exact (hw i).2⟩

end LeanQueueingTheory.Markov.StationaryLimit

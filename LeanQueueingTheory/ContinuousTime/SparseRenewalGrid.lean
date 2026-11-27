import LeanQueueingTheory.ContinuousTime.Epochs
import LeanQueueingTheory.ContinuousTime.EquilibriumScaling
import LeanQueueingTheory.Probability.SparseSuperposition

/-! # Corrected theorem 2.6: equilibrium sparse superposition on finite grids

The first epoch has the equilibrium residual law. The next interarrival gap has
the positive lifetime law and is independent of the first epoch. Subsequent gaps
may even be dependent. In a shrinking window, only the chance of a second epoch
matters. Copies of the entire input stream are independent.
-/
namespace LeanQueueingTheory.ContinuousTime.SparseRenewal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
open EquilibriumInterval LeanQueueingTheory.Probability.SparseSuperposition

variable {Ω I E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def cell (a b : I → ℝ) (k : ℕ) (x : ℝ) : Option I := by
  classical
  exact if h : ∃ i, x ∈ Ioc (a i/k) (b i/k) then some h.choose else none

private theorem cell_eq {a b : I → ℝ} (hd : Pairwise (fun i j => Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j))))
    (k : ℕ) (x : ℝ) (i : I) : cell a b k x = some i ↔ x ∈ Ioc (a i/k) (b i/k) := by
  classical
  by_cases hk : k = 0
  · simp [cell, hk]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have he (j : I) : x ∈ Ioc (a j/k) (b j/k) ↔ x*k ∈ Ioc (a j) (b j) := by
    simp [mem_Ioc, div_lt_iff₀ hk', le_div_iff₀ hk']
  unfold cell
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro hx
      by_contra hne
      exact Set.disjoint_left.mp (hd hne) ((he h.choose).mp h.choose_spec) ((he i).mp hx)
  · exact ⟨by simp, fun hx => False.elim (h ⟨i,hx⟩)⟩

private theorem count_one_or_zero (e : Epochs) {u : ℝ} (h : u < e.time 1) :
    e.count u = if e.time 0 ≤ u then 1 else 0 := by
  have h1 := (e.count_le u 1).mpr h
  have h0 := e.count_le u 0
  split_ifs with hstart
  · have hne : ¬e.count u ≤ 0 := fun he => (not_lt_of_ge hstart) (h0.mp he)
    omega
  · exact Nat.eq_zero_of_le_zero (h0.mpr (lt_of_not_ge hstart))

noncomputable def gridValue (v : I → E) (a b : I → ℝ) (e : Epochs) (k : ℕ) :=
  ∑ i, ((e.count (b i/k) - e.count (a i/k) : ℕ) : ℝ) • v i

theorem measurable_gridValue (v : I → E) (a b : I → ℝ) (e : Ω → Epochs)
    (he : ∀ j, Measurable (fun ω => (e ω).time j)) (k : ℕ) :
    Measurable (fun ω => gridValue v a b (e ω) k) := by
  apply Finset.measurable_sum
  intro i _
  apply Measurable.smul _ measurable_const
  exact (Measurable.of_discrete (f := fun x : ℕ => (x : ℝ))).comp
    ((Epochs.measurable_count he measurable_const).sub (Epochs.measurable_count he measurable_const))

noncomputable def gridLaw (v : I → E) (a b : I → ℝ) (e : Ω → Epochs)
    (he : ∀ j, Measurable (fun ω => (e ω).time j)) (k : ℕ) : ProbabilityMeasure E :=
  let X := fun ω => gridValue v a b (e ω) k
  let : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map (measurable_gridValue v a b e he k).aemeasurable
  ⟨copies (P.map X) k, inferInstance⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem proxy_eq (v : I → E) {a b : I → ℝ}
    (hab : ∀ i, a i ≤ b i)
    (hd : Pairwise (fun i j => Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j))))
    (e : Epochs) (k : ℕ) {T : ℝ} (hT : ∀ i, b i ≤ T) (h : T/k < e.time 1) :
    gridValue v a b e k = (cell a b k (e.time 0)).elim 0 v := by
  classical
  have hc (u : ℝ) (hu : u ≤ T) :=
    count_one_or_zero e ((div_le_div_of_nonneg_right hu (Nat.cast_nonneg k)).trans_lt h)
  have he (i : I) : ((e.count (b i/k) - e.count (a i/k) : ℕ) : ℝ) • v i =
      if cell a b k (e.time 0) = some i then v i else 0 := by
    rw [hc _ (hT i), hc _ ((hab i).trans (hT i)), if_congr (cell_eq hd k _ i) rfl rfl]
    have hle := div_le_div_of_nonneg_right (hab i) (Nat.cast_nonneg k)
    simp only [mem_Ioc]
    split_ifs <;> simp_all
    grind
  unfold gridValue
  simp_rw [he]
  cases cell a b k (e.time 0) with
  | none => simp
  | some j => simp

/-- Finite-dimensional convergence on any finite family of disjoint time cells.
For the coordinate unit vectors v these are the joint grid increment laws. -/
theorem equilibrium_grid_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x : ℝ => x) μ) (hm : 0 < ∫ x, x ∂μ)
    (e : Ω → Epochs) (he : ∀ j, Measurable (fun ω => (e ω).time j))
    (hR : HasLaw (fun ω => (e ω).time 0) (residualLaw μ) P)
    (hG : HasLaw (fun ω => (e ω).time 1 - (e ω).time 0) μ P)
    (hRG : IndepFun (fun ω => (e ω).time 0) (fun ω => (e ω).time 1 - (e ω).time 0) P)
    (hstart : ∀ ω, 0 ≤ (e ω).time 0)
    (v : I → E) (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hd : Pairwise (fun i j => Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j))))
    {T : ℝ} (hT₀ : 0 ≤ T) (hT : ∀ i, b i ≤ T) :
    let r := fun i => (⟨(b i-a i)/(∫ x, x ∂μ), div_nonneg (sub_nonneg.mpr (hab i)) hm.le⟩ : ℝ≥0)
    Tendsto (gridLaw (P := P) v a b e he) atTop (@nhds (ProbabilityMeasure E) _ ⟨target v r, instIsProbabilityMeasureTarget v r⟩) := by
  intro r
  let X := fun k ω => gridValue v a b (e ω) k
  have hx := measurable_gridValue v a b e he
  let R := fun ω => (e ω).time 0
  let G := fun ω => (e ω).time 1 - R ω
  let tag := fun k ω => cell a b k (R ω)
  let : IsProbabilityMeasure (residualLaw μ) := residual_probability μ hp hi hm
  have hevent (k : ℕ) (i : I) : {ω | tag k ω = some i} = R ⁻¹' Ioc (a i/k) (b i/k) :=
    Set.ext (fun ω => cell_eq hd k (R ω) i)
  apply grid_limit v r X hx tag (fun k i => hevent k i ▸ he 0 measurableSet_Ioc)
  · intro i
    have hmass (k : ℕ) : P.real {ω | tag k ω = some i} =
        cdf (residualLaw μ) (b i/k) - cdf (residualLaw μ) (a i/k) := by
      rw [hevent]
      change P.real {ω | R ω ∈ Ioc (a i/k) (b i/k)} = _
      rw [hR.measureReal_eq (p := fun u => u ∈ Ioc (a i/k) (b i/k)) measurableSet_Ioc]
      change (residualLaw μ).real (Ioc _ _) = _
      rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.mpr (div_le_div_of_nonneg_right (hab i)
        (Nat.cast_nonneg k))) measurableSet_Iic, cdf_eq_real, cdf_eq_real]
    simp_rw [hmass,mul_sub]
    change Tendsto _ _ (𝓝 ((b i-a i)/(∫ x, x ∂μ)))
    simpa only [sub_div] using (residual_scaling μ hp hi hm ((ha i).trans (hab i))).sub
      (residual_scaling μ hp hi hm (ha i))
  · have bound (k : ℕ) : P.real {ω | X k ω ≠ (tag k ω).elim 0 v} ≤
        cdf (residualLaw μ) (T/k) * cdf μ (T/k) := by
      let u := T/k
      have hsubset : {ω | X k ω ≠ (tag k ω).elim 0 v} ⊆ R ⁻¹' Iic u ∩ G ⁻¹' Iic u := by
        intro ω hw
        have h₂ : (e ω).time 1 ≤ u := le_of_not_gt (fun h => hw (proxy_eq v hab hd _ k hT h))
        have h₀ := (e ω).ordered (show 0 < 1 by decide)
        exact ⟨h₀.le.trans h₂, (sub_le_self _ (hstart ω)).trans h₂⟩
      apply (measureReal_mono hsubset).trans_eq
      rw [measureReal_def, hRG.measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Iic,
        ENNReal.toReal_mul, cdf_eq_real, cdf_eq_real]
      exact congrArg₂ (· * ·) (hR.measureReal_eq (p := fun x => x ∈ Iic u) measurableSet_Iic)
        (hG.measureReal_eq (p := fun x => x ∈ Iic u) measurableSet_Iic)
    apply squeeze_zero (fun k => mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg)
      (fun k => mul_le_mul_of_nonneg_left (bound k) (Nat.cast_nonneg k))
    simpa [mul_assoc] using (residual_scaling μ hp hi hm hT₀).mul (gap_small_window μ hp hT₀)

end LeanQueueingTheory.ContinuousTime.SparseRenewal

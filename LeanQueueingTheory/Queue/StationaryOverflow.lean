import LeanQueueingTheory.Queue.BackwardWorkload
import LeanQueueingTheory.Probability.OverflowBounds

/-! # The exact stationary overflow exponent (§8.2.2) -/
namespace LeanQueueingTheory.Queue.BackwardWorkload
open MeasureTheory ProbabilityTheory Set Real Filter
open LeanQueueingTheory.Probability.LargeDeviations
open scoped Topology ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Sufficient block conditions for a dependent input. The block cumulant
and the open-set probability bound enter separate sides of the proof. -/
theorem block_exponent {A : ℕ → Ω → ℝ} {C : ℝ} (stable : (∫ u, u ∂μ) < C)
    (lower : BlockLower P A (rate id μ))
    (moment : ∀ t, Feasible μ C t → (∀ n, Integrable (fun ω => exp (t*A n ω)) P) ∧
      Tendsto (fun n : ℕ => cgf (A n) P t/n) atTop (𝓝 (cgf id μ t))) :
    Tendsto (fun q : ℝ => logScale (overflowProb P A C q) q) atTop (𝓝 (-adjustment μ C)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · rw [←excursion_duality stable]
    exact overflow_lower lower (rate_nonneg id μ) C
  · rw [EReal.le_neg]
    apply max_le
    · have h : limsup (fun q : ℝ => logScale (overflowProb P A C q) q) atTop ≤ ((0:ℝ):EReal) := by
        apply logScale_limsup (c := 0) tendsto_id
        exact Eventually.of_forall (fun q => by simpa [overflowProb] using (prob_le_one (μ := P) (s := ⋃ n, {ω | q ≤ A n ω-(n:ℝ)*C})))
      simpa using EReal.neg_strictAnti.antitone h
    · apply iSup_le; intro t
      have hi := moment t.val t.property
      have h := overflow_upper_scgf t.property.1 hi.1 hi.2 t.property.2.2
      exact EReal.le_neg.mp (by simpa only [EReal.coe_neg] using h)

def offered (X : ℕ → Ω → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, X i

omit [IsProbabilityMeasure P] in
private theorem iid_lower {X : ℕ → Ω → ℝ} (law : ∀ i, HasLaw (X i) μ P) (ind : iIndepFun X P) :
    BlockLower P (offered X) (rate id μ) := by
  intro U ho y hy
  have entry (n : ℕ) : P {ω | offered X n ω / n ∈ U} = Cramer.prob μ n U := by
    have e := Cramer.prob_iid (X := fun i : Fin n => X i) (fun i => law i) (ind.precomp Fin.val_injective) ho.measurableSet
    have sum (ω : Ω) : (∑ i : Fin n, X i ω) = ∑ i ∈ Finset.range n, X i ω :=
      Fin.sum_univ_eq_sum_range (fun i => X i ω) n
    simpa only [offered,Finset.sum_apply,Cramer.average,sum] using e
  simp_rw [entry]
  exact (EReal.neg_strictAnti.antitone (iInf_le (fun u : interior U => rate id μ u)
    ⟨y,ho.interior_eq.symm ▸ hy⟩)).trans (Cramer.open_lower U)

/-- All block hypotheses follow from the actual iid observations. -/
theorem iid_exponent {X : ℕ → Ω → ℝ} (law : ∀ i, HasLaw (X i) μ P) (hm : ∀ i, Measurable (X i))
    (ind : iIndepFun X P) {C : ℝ} (stable : (∫ u, u ∂μ) < C) :
    Tendsto (fun q : ℝ => logScale (overflowProb P (offered X) C q) q) atTop (𝓝 (-adjustment μ C)) := by
  apply block_exponent stable (iid_lower law ind)
  intro t ht
  have integr (i) : Integrable (fun ω => exp (t*X i ω)) P :=
    ((law i).measurePreserving (hm i)).integrable_comp_of_integrable ht.2.1
  have eq (i) : cgf (X i) P t = cgf id μ t := congrArg log ((law i).integral_comp
    (f := fun u => exp (t*u)) (by fun_prop))
  refine ⟨fun n => ind.integrable_exp_mul_sum hm (fun i _ => integr i),?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [offered,ind.cgf_sum hm (fun i _ => integr i),eq,hn.ne']

/-- Theorem 8.2 at every time of the stationary, reflected queue. This
includes infinite exponents (bounded workload) and zero exponents. -/
theorem stationary_exponent {C : ℝ} (hi : Integrable id μ) (stable : (∫ u, u ∂μ) < C) (k : ℤ) :
    Tendsto (fun q : ℝ => logScale (paths μ {u | q ≤ level C k u}) q) atTop (𝓝 (-adjustment μ C)) := by
  have h := iid_exponent (past_law (μ := μ) k) (measurable_past k) (past_indep k) stable
  apply h.congr
  intro q
  rw [overflow hi stable]
  simp [overflowProb,offered,block]

theorem stationary_upper {C : ℝ} (hi : Integrable id μ) (stable : (∫ u, u ∂μ) < C) (k : ℤ) :
    limsup (fun q : ℝ => logScale (paths μ {u | q ≤ level C k u}) q) atTop ≤ -adjustment μ C :=
  (stationary_exponent hi stable k).limsup_eq.le

theorem stationary_lower {C : ℝ} (hi : Integrable id μ) (stable : (∫ u, u ∂μ) < C) (k : ℤ) :
    -excursionCost μ C ≤ liminf (fun q : ℝ => logScale (paths μ {u | q ≤ level C k u}) q) atTop := by
  rw [excursion_duality stable,(stationary_exponent hi stable k).liminf_eq]

end
end LeanQueueingTheory.Queue.BackwardWorkload

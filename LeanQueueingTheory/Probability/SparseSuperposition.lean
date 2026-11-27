import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # A finite-dimensional Poisson limit for independent sparse sources

A tag records the cell of the first event or no event. The true grid vector
may differ from its one-event approximation with probability o(1/n).
The limit law is a sum of independent Poisson counts times the cell vectors.
-/
namespace LeanQueueingTheory.Probability.SparseSuperposition
open Set MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology NNReal RealInnerProductSpace

variable {E I Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype I] [MeasurableSpace Ω]

/-- Convolution law of n independent copies, with the empty sum at zero. -/
noncomputable def copies (μ : Measure E) : ℕ → Measure E
  | 0 => Measure.dirac 0
  | n+1 => μ ∗ copies μ n

instance (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (copies μ n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih => unfold copies; infer_instance

theorem char_copies (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) (t : E) :
    charFun (copies μ n) t = charFun μ t ^ n := by
  induction n with
  | zero => simp [copies, charFun_dirac]
  | succ n ih => rw [copies, charFun_conv, ih, pow_succ']

/-- Distribution of the actual sum on any space carrying independent copies. -/
theorem independent_sum_law {Z : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure E} [IsProbabilityMeasure μ] (hi : iIndepFun Z P) (hz : ∀ n, HasLaw (Z n) μ P)
    (n : ℕ) : HasLaw (fun ω => ∑ j ∈ Finset.range n, Z j ω) (copies μ n) P := by
  induction n with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty, copies] using
      (hasLaw_dirac_of_ae_eq (P := P) (Filter.Eventually.of_forall (fun _ => rfl)) :
        HasLaw (fun _ : Ω => (0 : E)) (Measure.dirac 0) P)
  | succ n ih =>
    have hind := hi.indepFun_finsetSum_of_notMem₀ (fun j => (hz j).aemeasurable)
      (Finset.notMem_range_self (n := n))
    have he : (∑ j ∈ Finset.range n, Z j) = (fun ω => ∑ j ∈ Finset.range n, Z j ω) := by
      ext ω
      simp
    rw [he] at hind
    simpa only [copies, Finset.sum_range_succ (f := fun j => Z j _) n,
      add_comm (Z n _)] using hind.symm.hasLaw_fun_add (hz n) ih

/-- Joint independent Poisson counts on a finite observation grid, pushed
forward by the selected cell vectors. -/
noncomputable def target (v : I → E) (r : I → ℝ≥0) : Measure E :=
  (Measure.pi (fun i => poissonMeasure (r i))).map (fun n => ∑ i, (n i : ℝ) • v i)

instance (v : I → E) (r : I → ℝ≥0) : IsProbabilityMeasure (target v r) :=
  Measure.isProbabilityMeasure_map (Measurable.of_discrete.aemeasurable)

private noncomputable def phase (t x : E) : ℂ := exp (⟪x,t⟫ * Complex.I)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_phase (t x : E) : ‖phase t x‖ = 1 := by simp [phase]

theorem char_target (v : I → E) (r : I → ℝ≥0) (t : E) :
    charFun (target v r) t = exp (∑ i, (r i : ℂ) * (exp (⟪v i,t⟫ * Complex.I) - 1)) := by
  rw [target, charFun_apply, integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  simp only [sum_inner, real_inner_smul_left, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod
    (fun (i : I) (n : ℕ) => exp ((((n : ℝ) : ℂ) * (⟪v i,t⟫ : ℂ)) * Complex.I))]
  apply Finset.prod_congr rfl
  intro i _
  have h := charFun_map_cast_poissonMeasure (r i) ⟪v i,t⟫
  rw [charFun_apply, integral_map .of_discrete (by fun_prop)] at h
  simpa [RCLike.inner_apply, mul_comm] using h

variable {P : Measure Ω} [IsProbabilityMeasure P]

omit [FiniteDimensional ℝ E] in
private theorem phase_integrable (t : E) {X : Ω → E} (hm : Measurable X) :
    Integrable (fun ω => phase t (X ω)) P := by
  refine ⟨(show Measurable (fun ω => phase t (X ω)) by unfold phase; fun_prop).aestronglyMeasurable, ?_⟩
  exact HasFiniteIntegral.of_bounded (Eventually.of_forall (fun ω => (norm_phase t (X ω)).le))

private theorem phase_error (t : E) {X Y : Ω → E} (hx : Measurable X) (hy : Measurable Y) :
    ‖(∫ ω, phase t (X ω) ∂P) - (∫ ω, phase t (Y ω) ∂P)‖ ≤
      2 * P.real {ω | X ω ≠ Y ω} := by
  let B := {ω | X ω ≠ Y ω}
  have hm : MeasurableSet B := (measurableSet_eq_fun hx hy).compl
  let f := fun ω => phase t (X ω) - phase t (Y ω)
  have he : f = B.indicator f := by
    ext ω
    by_cases h : X ω = Y ω <;> simp [B, f, h]
  rw [← integral_sub (phase_integrable t hx) (phase_integrable t hy)]
  change ‖∫ ω, f ω ∂P‖ ≤ _
  conv_lhs => rw [he, integral_indicator hm]
  apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
  intro ω _
  simpa [f, norm_phase, one_add_one_eq_two] using norm_sub_le (phase t (X ω)) (phase t (Y ω))

omit [MeasurableSpace Ω] in
private theorem tag_sum {V : Type*} [AddCommMonoid V] (w : I → V) (tag : Ω → Option I) (ω : Ω) :
    (tag ω).elim 0 w = ∑ i, ({x | tag x = some i} : Set Ω).indicator (fun _ => w i) ω := by
  classical
  cases h : tag ω with
  | none => simp [Set.indicator, h]
  | some j => simp [Set.indicator, h, Finset.sum_ite_eq]

private theorem measurable_tag (v : I → E) (tag : Ω → Option I)
    (hm : ∀ i, MeasurableSet {ω | tag ω = some i}) :
    Measurable (fun ω => (tag ω).elim 0 v) := by
  simp_rw [tag_sum v tag]
  exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator (hm i))

private theorem char_tag (t : E) (v : I → E) (tag : Ω → Option I)
    (hm : ∀ i, MeasurableSet {ω | tag ω = some i}) :
    (∫ ω, phase t ((tag ω).elim 0 v) ∂P) - 1 =
      ∑ i, (P.real {ω | tag ω = some i} : ℂ) * (phase t (v i) - 1) := by
  have he (ω : Ω) : phase t ((tag ω).elim 0 v) - 1 =
      (tag ω).elim 0 (fun i => phase t (v i)-1) := by
    cases tag ω <;> simp [phase]
  have hone : (∫ _ : Ω, (1 : ℂ) ∂P) = 1 := by simp
  conv_lhs => rw [← hone, ← integral_sub (phase_integrable t (measurable_tag v tag hm))
    (integrable_const (1 : ℂ))]
  simp_rw [he, tag_sum _ tag]
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (hm i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator_const _ (hm i)]
  rfl

/-- Weak convergence of the entire finite-dimensional sum, tested on every
bounded continuous function. Cell probabilities and multiple-event errors
are one-source assumptions; independence enters through the convolution power. -/
theorem grid_limit (v : I → E) (r : I → ℝ≥0) (X : ℕ → Ω → E) (hx : ∀ n, Measurable (X n))
    (tag : ℕ → Ω → Option I) (hm : ∀ n i, MeasurableSet {ω | tag n ω = some i})
    (hr : ∀ i, Tendsto (fun n : ℕ => n * P.real {ω | tag n ω = some i}) atTop (𝓝 (r i : ℝ)))
    (hb : Tendsto (fun n : ℕ => n * P.real {ω | X n ω ≠ (tag n ω).elim 0 v}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (⟨copies (P.map (X n)) n, by
      let : IsProbabilityMeasure (P.map (X n)) := Measure.isProbabilityMeasure_map (hx n).aemeasurable
      infer_instance⟩ : ProbabilityMeasure E)) atTop (@nhds (ProbabilityMeasure E) _ ⟨target v r, inferInstance⟩) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  let c := fun n => ∫ ω, phase t (X n ω) ∂P
  let b := fun n => ∫ ω, phase t ((tag n ω).elim 0 v) ∂P
  let L := ∑ i, (r i : ℂ)*(phase t (v i)-1)
  have h₁ : Tendsto (fun n : ℕ => (n : ℂ)*(c n-b n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => 2*(n * P.real {ω | X n ω ≠ (tag n ω).elim 0 v}))
    · intro n
      rw [norm_mul, Complex.norm_natCast, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (phase_error t (hx n) (measurable_tag v _ (hm n))) (by positivity)
    · simpa using hb.const_mul 2
  have h₂ : Tendsto (fun n : ℕ => (n : ℂ)*(b n-1)) atTop (𝓝 L) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ =>
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hr i)).mul_const (phase t (v i)-1))
    apply h.congr
    intro n
    simp only [b, char_tag t v _ (hm n), Finset.mul_sum, Function.comp_apply, Complex.ofReal_mul,
      Complex.ofReal_natCast, mul_assoc]
  have hmain : Tendsto (fun n : ℕ => (n : ℂ)*(c n-1)) atTop (𝓝 L) := by
    simpa only [zero_add, ← mul_add, sub_add_sub_cancel] using h₁.add h₂
  have hc := Complex.tendsto_one_add_pow_exp_of_tendsto hmain
  change Tendsto (fun n => charFun (copies (P.map (X n)) n) t) _ (𝓝 (charFun (target v r) t))
  rw [char_target]
  apply hc.congr
  intro n
  let : IsProbabilityMeasure (P.map (X n)) := Measure.isProbabilityMeasure_map (hx n).aemeasurable
  rw [char_copies, charFun_apply, integral_map (hx n).aemeasurable (by fun_prop)]
  simp [c, phase]

end LeanQueueingTheory.Probability.SparseSuperposition

import LeanQueueingTheory.Markov.PhaseTransforms

/-! # The independent convolution theorem stated with textbook CDFs -/
namespace LeanQueueingTheory.Markov.PhaseType.Representation
open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem convolution_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Representation I) (S : Representation J) {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (ind : IndepFun X Y P) (hX : ∀ t, 0 ≤ t → cdf (P.map X) t = 1-R.survival t)
    (hY : ∀ t, 0 ≤ t → cdf (P.map Y) t = 1-S.survival t) {t : ℝ} (ht : 0 ≤ t) :
    cdf (P.map (fun ω => X ω + Y ω)) t = 1 - (concatenate R S).survival t := by
  let := Measure.isProbabilityMeasure_map (μ := P) hx.aemeasurable
  let := Measure.isProbabilityMeasure_map (μ := P) hy.aemeasurable
  rw [(R.convolution S hx hy ind ⟨hx.aemeasurable,R.identify _ hX⟩ ⟨hy.aemeasurable,S.identify _ hY⟩).map_eq]
  exact (concatenate R S).lifetime_cdf ht

def onePhase : Representation Unit where
  initial _ := 1
  normalized := by simp
  generator := -1
  off_diag i j h := (h (Subsingleton.elim ..)).elim
  row_sum i := by simp
  nonsingular := isUnit_one.neg

theorem onePhase_transform {s : ℝ} (hs : 0 ≤ s) :
    ∫ t, Real.exp (-s*t) ∂onePhase.lifetime = (s+1)⁻¹ := by
  have sol : onePhase.Resolves s (fun _ => (s+1)⁻¹) := by
    intro i
    simp [onePhase,exitRate]
    field_simp [show s+1≠0 by linarith]
  rw [onePhase.lifetime_transform hs,← onePhase.unique_transfer hs sol]
  simp [transferValue,onePhase]

/-- If the two unit-rate lifetimes are identical, their sum has transform
one third at parameter one. Independent convolution has transform one fourth. -/
theorem identical_not_convolution :
    onePhase.lifetime.map (fun x : ℝ => x+x) ≠ (concatenate onePhase onePhase).lifetime := by
  intro eq
  have h := congrArg (fun μ : Measure ℝ => ∫ t, Real.exp (-1*t) ∂μ) eq
  rw [integral_map (by fun_prop) (by fun_prop)] at h
  have left : (∫ x, Real.exp (-1*(x+x)) ∂onePhase.lifetime) = (2+1:ℝ)⁻¹ := by
    simp_rw [show ∀ x : ℝ, -1*(x+x) = -2*x by intro x; ring]
    exact onePhase_transform (s := 2) (by norm_num)
  have prod := onePhase.convolution onePhase (P := onePhase.lifetime.prod onePhase.lifetime) measurable_fst measurable_snd
    (indepFun_prod (X := @id ℝ) (Y := @id ℝ) measurable_id measurable_id)
    measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw
  have right := prod.integral_comp (f := fun t : ℝ => Real.exp (-1*t)) (by fun_prop)
  change (∫ z : ℝ × ℝ, Real.exp (-1*(z.1+z.2)) ∂onePhase.lifetime.prod onePhase.lifetime) = _ at right
  simp_rw [mul_add,Real.exp_add] at right
  rw [integral_prod_mul (fun t : ℝ => Real.exp (-1*t)) (fun t : ℝ => Real.exp (-1*t)),
    onePhase_transform (s := 1) (by norm_num)] at right
  rw [left,← right] at h
  norm_num at h

end LeanQueueingTheory.Markov.PhaseType.Representation

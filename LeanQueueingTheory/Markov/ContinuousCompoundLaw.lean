import LeanQueueingTheory.Markov.ContinuousCompound

/-! # Identifying the law of the continuous PH random sum -/
namespace LeanQueueingTheory.Markov.PhaseType.RandomSum
open Matrix MeasureTheory ProbabilityTheory Set Representation
open scoped NNReal ENNReal
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (R : Representation I) (E : DiscretePH J)

private theorem laplace_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : ℝ}
    (hs : 0 ≤ s) (hm : ∀ᵐ t ∂μ, 0 ≤ t) : Integrable (fun t => Real.exp (-s*t)) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [hm] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) ht)

theorem service_transform_mem {s : ℝ} (hs : 0 ≤ s) :
    (R.transferValue (R.transfer s)) ∈ Icc (0:ℝ) 1 := by
  rw [← R.lifetime_transform hs]
  refine ⟨integral_nonneg (fun _ => (Real.exp_pos _).le),?_⟩
  calc
    _ ≤ ∫ _ : ℝ, (1:ℝ) ∂R.lifetime := by
      apply integral_mono_ae (laplace_integrable _ hs R.lifetime_supported) (integrable_const _)
      exact R.lifetime_supported.mono (fun t ht => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) ht))
    _ = _ := by simp

theorem component_transform {s : ℝ} (hs : 0 ≤ s) (p : I×J) :
    (∫ t, Real.exp (-s*t) ∂(component R E (some p))) =
      R.transfer s p.1 * E.continuation (R.transferValue (R.transfer s)) p.2 := by
  let f := R.transferValue (R.transfer s)
  let x := R.transfer s
  let y := E.continuation f
  let v := fun q : I×J => x q.1*y q.2
  have sol : (startAt R E p).Resolves s v := by
    rintro ⟨i,j⟩
    change _ - _ = -(∑ q, compoundGenerator R E (i,j) q)
    rw [compound_exit]
    exact continuous_transfer R E.step E.exit (R.transfer_solves hs)
      (E.continuation_eq (service_transform_mem R hs)) i j
  rw [component,(startAt R E p).lifetime_transform hs,← (startAt R E p).unique_transfer hs sol]
  simp [transferValue,startAt,apply_ite NNReal.toReal,ite_mul,v,x,y,f]

theorem compound_transform {s : ℝ} (hs : 0 ≤ s) :
    (∫ t, Real.exp (-s*t) ∂law R E) = ∫ n, (∫ t, Real.exp (-s*t) ∂R.lifetime)^n ∂E.pmf.toMeasure := by
  rw [R.lifetime_transform hs,E.pgf (service_transform_mem R hs),law,mixtureLaw,integral_finsetSum_measure
    (fun o _ => (laplace_integrable _ hs (component_support R E o)).smul_measure (by simp))]
  simp only [integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul,Fintype.sum_option,component_transform R E hs]
  change E.atom*(∫ t : ℝ, Real.exp (-s*t) ∂Measure.dirac 0) +
    (∑ q : I×J, ((R.initial q.1:ℝ)*E.initial q.2)*
      (R.transfer s q.1 * E.continuation (R.transferValue (R.transfer s)) q.2)) = _
  rw [integral_dirac,mul_zero,Real.exp_zero,mul_one,Fintype.sum_prod_type]
  congr 1
  simp only [transferValue,dotProduct,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sum_support : ∀ᵐ t ∂(Probability.RandomCountSum.sums R.lifetime ∘ₘ E.pmf.toMeasure), 0 ≤ t := by
  apply Measure.ae_comp_of_ae_ae measurableSet_Ici
  apply ae_of_all
  intro n
  change ∀ᵐ t ∂(Measure.pi (fun _ : Fin n => R.lifetime)).map (fun x => ∑ i, x i), 0 ≤ t
  rw [ae_map_iff (by fun_prop) measurableSet_Ici]
  have h (i : Fin n) : ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => R.lifetime)), 0 ≤ x i :=
    (measurePreserving_eval (fun _ : Fin n => R.lifetime) i).quasiMeasurePreserving.ae R.lifetime_supported
  exact (ae_all_iff.mpr h).mono fun x hx => Finset.sum_nonneg (fun i _ => hx i)

/-- Independent summands, with their count independent of their lifetimes,
have precisely the PH law with the product generator and product initial row. -/
theorem continuous_compound_law :
    Probability.RandomCountSum.sums R.lifetime ∘ₘ E.pmf.toMeasure = law R E := by
  apply Probability.LaplaceUniqueness.ext (sum_support R E) (law_support R E)
  intro n
  simp only [← neg_mul]
  rw [compound_transform R E (Nat.cast_nonneg n)]
  apply Probability.RandomCountSum.transform _ _ (fun t : ℝ => Real.exp (-(n:ℝ)*t)) (by fun_prop)
    (by simp) (by intro x y; rw [mul_add,Real.exp_add])
    (laplace_integrable _ (Nat.cast_nonneg n) (sum_support R E))

/-- Omitting the zeroth convolution fails for a counting chain initialized
in the absorbing state with probability one. -/
theorem empty_count (h : ∀ j, E.initial j = 0) :
    (∀ n : ℕ, E.mass (n+1) = 0) ∧ law R E = Measure.dirac 0 := by
  constructor
  · intro n; simp [DiscretePH.mass,dotProduct,h]
  · unfold law mixtureLaw
    rw [Fintype.sum_option]
    have wa : startWeight R E none = 1 := by
      apply NNReal.eq
      change E.atom = 1
      simp [DiscretePH.atom,h]
    have wz (p : I×J) : startWeight R E (some p) = 0 := by
      apply NNReal.eq
      change (R.initial p.1:ℝ)*E.initial p.2 = 0
      rw [h,mul_zero]
    simp [wa,wz,component]

end LeanQueueingTheory.Markov.PhaseType.RandomSum

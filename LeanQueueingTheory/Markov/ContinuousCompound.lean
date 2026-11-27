import LeanQueueingTheory.Markov.PhaseRestartBlock
import LeanQueueingTheory.Markov.PhaseTransforms
import LeanQueueingTheory.Probability.RandomCountSum

/-! # A discrete PH number of continuous PH durations (Theorem 7.6)

The initial product row may have mass less than one. Its deficiency gives
a genuine atom at time zero, including the case of an identically zero count.
-/
namespace LeanQueueingTheory.Markov.PhaseType.RandomSum
open Matrix NormedSpace MeasureTheory ProbabilityTheory Set Representation
open scoped NNReal ENNReal Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (R : Representation I) (E : DiscretePH J)

noncomputable def compoundGenerator := block R.generator R.exitRate (fun i => (R.initial i:ℝ)) E.step

theorem compound_exit (i : I) (j : J) :
    -(∑ q, compoundGenerator R E (i,j) q) = R.exitRate i*E.exit j := by
  have a : ∑ k, (R.initial k:ℝ) = 1 := by exact_mod_cast R.normalized
  rw [compoundGenerator,block_row,a,mul_one]
  unfold Representation.exitRate DiscretePH.exit; ring

noncomputable def startAt (p : I×J) : Representation (I×J) where
  generator := compoundGenerator R E
  initial q := if q = p then 1 else 0
  normalized := by simp
  row_sum := by
    rintro ⟨i,j⟩
    exact neg_nonneg.mp ((compound_exit R E i j).symm ▸ mul_nonneg (R.exitRate_nonneg i) (E.exit_nonneg j))
  off_diag := by
    rintro ⟨i,j⟩ ⟨k,l⟩ ne
    apply add_nonneg _ (mul_nonneg (mul_nonneg (R.exitRate_nonneg _) (R.initial _).coe_nonneg) (E.nonneg _ _))
    by_cases he : l=j
    · subst l
      simpa using R.off_diag i k (fun h => ne (by rw [h]))
    · simp [he]
  nonsingular := by
    have a : ∑ i, (R.initial i:ℝ) = 1 := by exact_mod_cast R.normalized
    have h := block_unit 0 R.generator R.exitRate (fun i => (R.initial i:ℝ)) E.step
      (by simpa using R.nonsingular.neg) (by ext i; simp [mulVec,dotProduct,exitRate])
      (by simpa only [a,one_smul] using E.proper)
    simpa only [compoundGenerator,zero_smul,zero_sub,IsUnit.neg_iff] using h

noncomputable def startWeight : Option (I×J) → ℝ≥0
  | none => ⟨E.atom,E.atom_nonneg⟩
  | some (i,j) => R.initial i * ⟨E.initial j,E.initial_nonneg j⟩

theorem start_total : ∑ o, startWeight R E o = 1 := by
  apply NNReal.eq
  change ((∑ o, startWeight R E o : ℝ≥0) : ℝ) = 1
  have a : ∑ i, (R.initial i:ℝ) = 1 := by exact_mod_cast R.normalized
  simp only [Fintype.sum_option,Fintype.sum_prod_type,NNReal.coe_add,NNReal.coe_sum,startWeight,NNReal.coe_mul,
    ← Finset.mul_sum,DiscretePH.atom]
  change 1-(∑ j, E.initial j)+(∑ i, (R.initial i:ℝ)*(∑ j, E.initial j)) = 1
  rw [← Finset.sum_mul,a,one_mul]; ring

noncomputable def component : Option (I×J) → Measure ℝ
  | none => Measure.dirac 0
  | some p => (startAt R E p).lifetime

instance (o : Option (I×J)) : IsProbabilityMeasure (component R E o) := by
  cases o <;> dsimp [component] <;> infer_instance

theorem component_support (o : Option (I×J)) : ∀ᵐ t ∂component R E o, 0 ≤ t := by
  cases o with
  | none => simp [component]
  | some p => exact (startAt R E p).lifetime_supported

noncomputable def law := mixtureLaw (startWeight R E) (component R E)
instance : IsProbabilityMeasure (law R E) := mixture_probability _ (start_total R E) _

theorem law_support : ∀ᵐ t ∂law R E, 0 ≤ t := by
  apply ae_finsetSum_measure_iff.mpr
  exact fun j _ => Measure.ae_smul_measure (component_support R E j) _

/-- The product initial row and generator recover the textbook CDF directly,
even when the number of summands is zero with positive probability. -/
theorem compound_cdf {t : ℝ} (ht : 0 ≤ t) : cdf (law R E) t =
    1 - ∑ p : I×J, ((R.initial p.1:ℝ)*E.initial p.2) *
      (∑ q, exp (t • compoundGenerator R E) p q) := by
  rw [cdf_eq_real,measureReal_def,law,mixtureLaw,Measure.finsetSum_apply,ENNReal.toReal_sum]
  swap
  · exact fun j _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  simp only [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_toReal,Fintype.sum_option]
  have c (p : I×J) : ((component R E (some p)) (Iic t)).toReal =
      1 - ∑ q, exp (t • compoundGenerator R E) p q := by
    have h := (startAt R E p).lifetime_cdf ht
    rw [cdf_eq_real,measureReal_def] at h
    simpa [component,survival,startAt,apply_ite NNReal.toReal,ite_mul] using h
  simp_rw [c,mul_sub,mul_one,Finset.sum_sub_distrib]
  have h := congrArg NNReal.toReal (start_total R E)
  simp only [Fintype.sum_option,NNReal.coe_add,NNReal.coe_sum,NNReal.coe_one] at h
  simp only [component,Measure.dirac_apply' _ measurableSet_Iic,Set.mem_Iic,ht,Set.indicator_of_mem,
    Pi.one_apply,ENNReal.toReal_one,mul_one]
  have w (p : I×J) : (startWeight R E (some p):ℝ) = (R.initial p.1:ℝ)*E.initial p.2 := rfl
  simp_rw [w] at *
  linarith only [h]

end LeanQueueingTheory.Markov.PhaseType.RandomSum

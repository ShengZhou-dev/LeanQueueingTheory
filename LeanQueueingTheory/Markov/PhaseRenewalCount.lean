import LeanQueueingTheory.Markov.BatchMarkovEquations
import LeanQueueingTheory.Markov.PhaseTransforms

/-! # Ordinary PH renewal counts from each initial phase

An extra column accumulates the number of marked restarts. Poissonization of
this finite matrix computes the first moment of the unbounded count.
-/
namespace LeanQueueingTheory.Markov.BatchMarkov
open MeasureTheory ProbabilityTheory Matrix NormedSpace Set PhaseType
open scoped NNReal ENNReal Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (R : PhaseType.Representation I)
noncomputable def meanStep (R : PhaseType.Representation I) (i : I) := ((ofPH R).speed:ℝ)⁻¹*R.exitRate i
noncomputable def augmented (R : PhaseType.Representation I) : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ :=
  fromBlocks ((ofPH R).stepMatrix 1) (fun i _ => meanStep R i) 0 1

theorem power_blocks (n : ℕ) :
    ((augmented R)^n).toBlocks₁₁=((ofPH R).stepMatrix 1)^n ∧ ((augmented R)^n).toBlocks₂₁=0 ∧
      ((augmented R)^n).toBlocks₂₂=1 := by
  induction n with
  | zero =>
    simp only [pow_zero]; refine ⟨?_,?_,?_⟩ <;> ext i j <;> simp [toBlocks₁₁,toBlocks₂₁,toBlocks₂₂,Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ',←fromBlocks_toBlocks ((augmented R)^n),augmented,fromBlocks_multiply]
    simp only [augmented] at ih
    simp only [toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂,
      ih.1,ih.2.1,ih.2.2,Matrix.mul_zero,Matrix.zero_mul,one_mul,add_zero,zero_add,pow_succ',and_self]

noncomputable def countColumn (n : ℕ) (i : I) := (augmented R^n) (.inl i) (.inr ())

theorem column_succ (n : ℕ) (i : I) :
    countColumn R (n+1) i = (((ofPH R).stepMatrix 1) *ᵥ countColumn R n) i + meanStep R i := by
  rw [countColumn,pow_succ',Matrix.mul_apply,Fintype.sum_sum_type]
  have bot := congrFun (congrFun (power_blocks R n).2.2 ()) ()
  change (augmented R^n) (.inr ()) (.inr ())=1 at bot
  simp only [Fintype.sum_unique]; rw [bot,mul_one]; rfl

theorem column_nonneg (n : ℕ) (i : I) : 0≤countColumn R n i := by
  induction n generalizing i with
  | zero => simp [countColumn]
  | succ n ih =>
    rw [column_succ]
    exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg ENNReal.toReal_nonneg (ih j))
      (mul_nonneg (inv_nonneg.mpr (ofPH R).speed.coe_nonneg) (R.exitRate_nonneg i))

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem one_count (x : State I) :
    (∫⁻ y, (y.1:ℝ≥0∞) ∂(ofPH R).kernel x) = (x.1:ℝ≥0∞)+ENNReal.ofReal (meanStep R x.2) := by
  change (∫⁻ y, _ ∂(((ofPH R).mark x.2).map (advance x)).toMeasure) = _
  rw [←PMF.toMeasure_map _ _ Measurable.of_discrete,lintegral_map Measurable.of_discrete Measurable.of_discrete]
  change (∫⁻ u : I × ℕ, ((x.1+u.2:ℕ):ℝ≥0∞) ∂((ofPH R).mark x.2).toMeasure) = _
  simp_rw [Nat.cast_add]
  rw [lintegral_add_left measurable_const _,lintegral_const,measure_univ,mul_one,lintegral_countable',ENNReal.tsum_prod',tsum_fintype]
  congr 1
  rw [meanStep,←R.restart_total,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg
    (inv_nonneg.mpr (ofPH R).speed.coe_nonneg) (show 0≤R.restart x.2 j from mul_nonneg (R.exitRate_nonneg _) (R.initial j).coe_nonneg))]
  apply Finset.sum_congr rfl; intro j _
  rw [tsum_eq_single 1]
  · simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),Nat.cast_one,one_mul]; rfl
  · intro n hn; cases n with
    | zero => simp
    | succ k =>
      have h : k≠0 := by omega
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      change _ * ENNReal.ofReal (_ * (if k=0 then R.restart x.2 j else 0)) = 0
      rw [if_neg h,mul_zero,ENNReal.ofReal_zero,mul_zero]

theorem count_ticks (n : ℕ) (x : State I) :
    (∫⁻ y, (y.1:ℝ≥0∞) ∂((ofPH R).kernel^n) x) = (x.1:ℝ≥0∞)+ENNReal.ofReal (countColumn R n x.2) := by
  induction n generalizing x with
  | zero => change (∫⁻ y, _ ∂Measure.dirac x)=_; simp [countColumn]
  | succ n ih =>
    rw [pow_succ]; change (∫⁻ y, _ ∂(((ofPH R).kernel^n) ∘ₖ (ofPH R).kernel) x)=_
    rw [Kernel.lintegral_comp _ _ _ Measurable.of_discrete]
    simp_rw [ih]
    rw [lintegral_add_left Measurable.of_discrete _,one_count]
    have e := (ofPH R).transform_step 1 x (fun j => ENNReal.ofReal (countColumn R n j))
    simp only [ENNReal.coe_one,one_pow,one_mul] at e
    have hm : 0≤(((ofPH R).stepMatrix 1) *ᵥ countColumn R n) x.2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg ENNReal.toReal_nonneg (column_nonneg R n j)
    have hs : 0≤meanStep R x.2 := mul_nonneg (inv_nonneg.mpr (ofPH R).speed.coe_nonneg) (R.exitRate_nonneg _)
    rw [e,column_succ,ENNReal.ofReal_add hm hs,add_assoc,add_comm (ENNReal.ofReal (meanStep R x.2))]; congr 2
    unfold Matrix.mulVec dotProduct
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => show 0≤(ofPH R).stepMatrix 1 x.2 j * countColumn R n j from
      mul_nonneg ENNReal.toReal_nonneg (column_nonneg R n j))]
    apply Finset.sum_congr rfl; intro j _
    rw [ENNReal.ofReal_mul (show 0≤(ofPH R).stepMatrix 1 x.2 j from ENNReal.toReal_nonneg),(ofPH R).gain_real 1 le_rfl]

noncomputable def renewalMean (t : ℝ≥0) (i : I) :=
  (∫⁻ y, (y.1:ℝ≥0∞) ∂Uniformization.transition (ofPH R).kernel (ofPH R).speed t (0,i)).toReal

theorem finite_mean (t : ℝ≥0) (i : I) :
    (∫⁻ y, (y.1:ℝ≥0∞) ∂Uniformization.transition (ofPH R).kernel (ofPH R).speed t (0,i)) ≠ ⊤ := by
  rw [Uniformization.transition,Uniformization.lintegral_mix]
  simp_rw [count_ticks,Nat.cast_zero,zero_add]
  rw [lintegral_countable']
  let μ := Probability.Poisson.countLaw (ofPH R).speed t
  have e := poisson_series (augmented R) (ofPH R).speed t (.inl i) (.inr ())
  have nn (n : ℕ) : 0≤μ.real {n}*countColumn R n i := mul_nonneg measureReal_nonneg (column_nonneg ..)
  have term (n : ℕ) : ENNReal.ofReal (countColumn R n i)*μ {n}=ENNReal.ofReal (μ.real {n}*countColumn R n i) := by
    rw [ENNReal.ofReal_mul measureReal_nonneg,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),mul_comm]
  change (∑' n, ENNReal.ofReal (countColumn R n i)*μ {n})≠⊤
  simp_rw [term]
  rw [←ENNReal.ofReal_tsum_of_nonneg nn e.summable]
  exact ENNReal.ofReal_ne_top

theorem mean_matrix (t : ℝ≥0) (i : I) :
    renewalMean R t i = exp ((t:ℝ) • (((ofPH R).speed:ℝ) • (augmented R-1))) (.inl i) (.inr ()) := by
  rw [renewalMean,Uniformization.transition,Uniformization.lintegral_mix]
  simp_rw [count_ticks,Nat.cast_zero,zero_add]
  rw [lintegral_countable',ENNReal.tsum_toReal_eq,←(poisson_series (augmented R) (ofPH R).speed t (.inl i) (.inr ())).tsum_eq]
  · apply tsum_congr; intro n
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (column_nonneg ..),mul_comm]; rfl
  · exact fun n => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

end LeanQueueingTheory.Markov.BatchMarkov

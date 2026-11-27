import LeanQueueingTheory.Markov.PhaseRenewalCount

/-! # Ordinary phase-type renewal function, equations (7.2.8–10) -/
namespace LeanQueueingTheory.Markov.BatchMarkov
open MeasureTheory ProbabilityTheory Matrix NormedSpace Set PhaseType
open scoped Matrix.Norms.Operator NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] (R : Representation I)

noncomputable def countGenerator := ((ofPH R).speed:ℝ) • (augmented R-1)
noncomputable def background : ConservativeGenerator I where
  G := R.renewalGenerator
  off := R.renewalGenerator_off_diag
  balanced := R.renewalGenerator_row

theorem background_symbol : (ofPH R).symbol 1 = (background R).G := by
  ext i j; simpa [background,Representation.renewalGenerator] using ph_symbol R 1 i j

theorem countGenerator_column (i : I) :
    countGenerator R (.inl i) (.inr ()) = R.exitRate i := by
  change ((ofPH R).speed:ℝ) * (meanStep R i - 0) = _
  rw [sub_zero,meanStep,←mul_assoc,mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr (ofPH R).speed_pos.ne'),one_mul]

theorem countGenerator_last : countGenerator R (.inr ()) (.inr ())=0 := by
  change ((ofPH R).speed:ℝ)*(1-1)=0; ring

theorem countGenerator_phase {t : ℝ} (ht : 0≤t) (i j : I) :
    exp (t • countGenerator R) (.inl i) (.inl j) = exp (t • (background R).G) i j := by
  let u := t.toNNReal
  have h₁ := poisson_series (augmented R) (ofPH R).speed u (.inl i) (.inl j)
  have h₂ := poisson_series ((ofPH R).stepMatrix 1) (ofPH R).speed u i j
  rw [←(ofPH R).symbol_eq 1 le_rfl,background_symbol] at h₂
  have h : (u:ℝ)=t := Real.coe_toNNReal _ ht
  rw [h] at h₁ h₂
  apply h₁.unique
  apply h₂.congr_fun
  intro n; congr 1
  exact congrFun (congrFun (power_blocks R n).1 i) j

noncomputable def flow (t : ℝ) (i : I) := (exp (t • (background R).G) *ᵥ R.exitRate) i

private noncomputable def applyColumn (v : I → ℝ) (i : I) : Matrix I I ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (M *ᵥ v) i
      map_add' := fun a b => congrFun (add_mulVec a b v) i
      map_smul' := fun r a => congrFun (smul_mulVec r a v) i }

theorem continuous_flow (i : I) : Continuous (fun t => flow R t i) :=
  (applyColumn R.exitRate i).continuous.comp (continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (background R).G t).continuousAt)

theorem flow_derivative {u : ℝ} (hu : 0≤u) (i : I) :
    HasDerivAt (fun t : ℝ => exp (t • countGenerator R) (.inl i) (.inr ())) (flow R u i) u := by
  have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_exp_smul_const (𝕂 := ℝ) (countGenerator R) u) (.inl i)) (.inr ())
  apply h.congr_deriv
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_unique (ι := Unit),countGenerator_last,mul_zero,add_zero]
  simp_rw [countGenerator_column,countGenerator_phase R hu]; rfl

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem ordinary_integral (t : ℝ≥0) (i : I) :
    renewalMean R t i = ∫ u in (0:ℝ)..t, flow R u i := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := (t:ℝ))
    (fun u hu => flow_derivative R (show 0≤u from (uIcc_of_le t.coe_nonneg ▸ hu).1) i)
    ((continuous_flow R i).intervalIntegrable _ _)
  rw [mean_matrix]; simpa [countGenerator] using h.symm

noncomputable def potential := (-R.generator)⁻¹ *ᵥ (fun _ => (1:ℝ))
noncomputable def meanGap := (fun j => (R.initial j:ℝ)) ⬝ᵥ potential R

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem gap_integral : (∫ x, x ∂R.lifetime) = meanGap R := by
  simpa [meanGap,potential] using R.lifetime_moment 1

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem potential_drift :
    (background R).G *ᵥ potential R = (fun i => -1 + meanGap R * R.exitRate i) := by
  have cancel : (-R.generator) *ᵥ potential R = fun _ => (1:ℝ) := by
    rw [potential,mulVec_mulVec,mul_nonsing_inv _ ((-R.generator).isUnit_iff_isUnit_det.mp R.nonsingular.neg),one_mulVec]
  rw [neg_mulVec] at cancel
  funext i; have h := congrFun cancel i
  change -(R.generator *ᵥ potential R) i = 1 at h
  change (∑ j, (R.generator i j + R.exitRate i*(R.initial j:ℝ))*potential R j) = _
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
  change (R.generator *ᵥ potential R) i + R.exitRate i * meanGap R = _
  linarith [mul_comm (R.exitRate i) (meanGap R)]

theorem phase_row_sum {u : ℝ} (hu : 0≤u) (i : I) : ∑ j, exp (u • (background R).G) i j = 1 := by
  have h (j : I) := (background R).transition_eq u.toNNReal i j
  simp only [Real.coe_toNNReal _ hu] at h
  simp_rw [←h]
  let : IsProbabilityMeasure (Uniformization.transition (background R).kernel (background R).rate u.toNNReal i) :=
    inferInstanceAs (IsProbabilityMeasure (Uniformization.mix (background R).kernel (Probability.Poisson.countLaw (background R).rate u.toNNReal) i))
  rw [sum_measureReal_singleton,Finset.coe_univ]; simp

/-- The potential correction is valid even for reducible phase generators. -/
theorem ordinary_closed (t : ℝ≥0) (i : I) :
    meanGap R * renewalMean R t i =
      (t:ℝ) + (exp ((t:ℝ) • (background R).G) *ᵥ potential R) i - potential R i := by
  let f := fun t : ℝ => (exp (t • (background R).G) *ᵥ potential R) i
  have slope (u : ℝ) (hu : 0≤u) : HasDerivAt f (-1+meanGap R * flow R u i) u := by
    have hh := (applyColumn (potential R) i).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (background R).G u)
    change HasDerivAt f (((exp (u • (background R).G)*(background R).G) *ᵥ potential R) i) u at hh
    apply hh.congr_deriv
    rw [←mulVec_mulVec,potential_drift]
    simp only [mulVec,dotProduct,mul_add,mul_neg,mul_one,Finset.sum_add_distrib,Finset.sum_neg_distrib,phase_row_sum R hu]
    congr 1
    simp only [flow,mulVec,dotProduct,Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have cf : Continuous (fun u => -1+meanGap R * flow R u i) :=
    continuous_const.add (continuous_const.mul (continuous_flow R i))
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := (t:ℝ))
    (fun u hu => slope u ((uIcc_of_le t.coe_nonneg ▸ hu).1)) (cf.intervalIntegrable ..)
  have hi : IntervalIntegrable (fun u => meanGap R * flow R u i) volume 0 (t:ℝ) :=
    (continuous_const.mul (continuous_flow R i)).intervalIntegrable ..
  rw [intervalIntegral.integral_add (intervalIntegrable_const (c := (-1:ℝ))) hi,
    intervalIntegral.integral_const_mul,←ordinary_integral] at eq
  simp [f] at eq; linarith

/-- Unit-exponential renewal count at time zero versus the constant term in (7.2.9). -/
theorem printed_ordinary_constant :
    (∫ n : ℕ, (n:ℝ) ∂Probability.Poisson.countLaw 1 0) ≠ (0:ℝ)+(1+1)/(2*1)+1*(1-1)*(-1) := by
  rw [Probability.Poisson.mean_countLaw]; norm_num

end LeanQueueingTheory.Markov.BatchMarkov

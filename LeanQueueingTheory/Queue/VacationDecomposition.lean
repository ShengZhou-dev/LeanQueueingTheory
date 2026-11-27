import LeanQueueingTheory.Queue.VacationWorkload
import LeanQueueingTheory.Probability.LaplaceUniqueness
import LeanQueueingTheory.ContinuousTime.RenewalTransform

/-! # Distributional waiting-time decomposition for repeated vacations

The second summand is the remaining part of a length-biased vacation. Both
summands are realized on an independent product space. Atoms at zero in the
vacation-duration law are allowed if its mean is positive.
-/
namespace LeanQueueingTheory.Queue.VacationWorkload
open MeasureTheory ProbabilityTheory Set Real StationaryWorkload ContinuousTime
open scoped NNReal ENNReal

noncomputable def onReal (μ : Measure ℝ≥0) := μ.map ((↑) : ℝ≥0 → ℝ)

instance (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] : IsProbabilityMeasure (onReal μ) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem supported (μ : Measure ℝ≥0) : ∀ᵐ x ∂onReal μ, 0 ≤ x := by
  apply (ae_map_iff (by fun_prop) measurableSet_Ici).mpr
  exact ae_of_all _ (fun x => x.coe_nonneg)

theorem onReal_transform (μ : Measure ℝ≥0) (t : ℝ) : Renewal.gapLST (onReal μ) t = lst μ t := by
  rw [Renewal.gapLST,onReal,integral_map (by fun_prop) (by fun_prop)]
  rfl

noncomputable abbrev residual (V : Measure ℝ≥0) := EquilibriumInterval.residualLaw (onReal V)

theorem residual_supported (V : Measure ℝ≥0) : ∀ᵐ x ∂residual V, 0 ≤ x := by
  apply (ae_map_iff (by fun_prop) measurableSet_Ici).mpr
  apply ae_cond_of_forall_mem (s := EquilibriumInterval.region)
    ((measurableSet_le measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd))
  intro z hz
  exact sub_nonneg.mpr hz.2.le

private theorem real_mean (V : Measure ℝ≥0) : (∫ x, x ∂onReal V) = mean V := by
  rw [onReal,integral_map (by fun_prop) (by fun_prop)]
  rfl

private theorem real_integrable (V : Measure ℝ≥0) (hv : Integrable (fun x : ℝ≥0 => (x:ℝ)) V) :
    Integrable (fun x : ℝ => x) (onReal V) :=
  (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hv

theorem residual_probability (V : Measure ℝ≥0) [IsProbabilityMeasure V]
    (hv : Integrable (fun x : ℝ≥0 => (x:ℝ)) V) (hm : 0 < mean V) : IsProbabilityMeasure (residual V) := by
  let : IsProbabilityMeasure (EquilibriumInterval.joint (onReal V)) :=
    EquilibriumInterval.joint_isProbability _ (supported V) (real_integrable V hv) ((real_mean V).symm ▸ hm)
  apply Measure.isProbabilityMeasure_map (μ := EquilibriumInterval.joint (onReal V)) (by fun_prop)

theorem residual_lst (V : Measure ℝ≥0) [IsProbabilityMeasure V]
    (hv : Integrable (fun x : ℝ≥0 => (x:ℝ)) V) (hm : 0 < mean V) {t : ℝ} (ht : 0 < t) :
    Renewal.gapLST (residual V) t = (1-lst V t)/(t*mean V) := by
  let := residual_probability V hv hm
  have h := Renewal.residual_transform_of_nonneg (onReal V) (supported V) (real_integrable V hv)
    ((real_mean V).symm ▸ hm) ht
  change Renewal.gapTransform (residual V) t = _ at h
  rw [Renewal.gapTransform_eq _ (residual_supported V) ht.le,
    onReal_transform,real_mean] at h
  have le : lst V t ≤ 1 := by
    calc
      _ ≤ ∫ _ : ℝ≥0, (1:ℝ) ∂V := integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
        (integrable_const _) (ae_of_all _ fun x => exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) x.coe_nonneg))
      _ = _ := by simp
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _ => (exp_pos _).le))
    (div_nonneg (sub_nonneg.mpr le) (mul_nonneg ht.le hm.le))).mp h

theorem independent_sum (W B V O : Measure ℝ≥0) [IsProbabilityMeasure W] [IsProbabilityMeasure B]
    [IsProbabilityMeasure V] [IsProbabilityMeasure O] {r ν : ℝ} (h : Stationary W B V r ν)
    (ordinary : StationaryWorkload.Stationary O B r) (hs : Integrable (fun b : ℝ≥0 => (b:ℝ)) B)
    (hv : Integrable (fun b : ℝ≥0 => (b:ℝ)) V) (hm : 0 < mean V) (stable : r * mean B < 1) :
    HasLaw (fun z : ℝ≥0 × ℝ => (z.1:ℝ)+z.2) (onReal W) (O.prod (residual V)) ∧
      IndepFun (fun z : ℝ≥0 × ℝ => (z.1:ℝ)) Prod.snd (O.prod (residual V)) := by
  let := residual_probability V hv hm
  let P := O.prod (residual V)
  let add := fun z : ℝ≥0 × ℝ => (z.1:ℝ)+z.2
  have hadd : Measurable add := by dsimp [add]; fun_prop
  have nonneg : ∀ᵐ x ∂P.map add, 0 ≤ x := by
    apply (ae_map_iff hadd.aemeasurable measurableSet_Ici).mpr
    exact (measurePreserving_snd (μ := O) (ν := residual V)).quasiMeasurePreserving.ae
      (residual_supported V) |>.mono (fun z hz => add_nonneg z.1.coe_nonneg hz)
  refine ⟨⟨hadd.aemeasurable,?_⟩,indepFun_prod (X := ((↑) : ℝ≥0 → ℝ)) (Y := @id ℝ) (by fun_prop) measurable_id⟩
  let : IsProbabilityMeasure (P.map add) := Measure.isProbabilityMeasure_map hadd.aemeasurable
  apply Probability.LaplaceUniqueness.ext nonneg (supported W)
  intro n
  rw [integral_map hadd.aemeasurable (by fun_prop)]
  simp only [add,mul_add,neg_add,exp_add]
  rw [integral_prod_mul (fun x : ℝ≥0 => exp (-((n:ℝ)*x))) (fun y : ℝ => exp (-((n:ℝ)*y)))]
  simp only [← neg_mul]
  change lst O n * Renewal.gapLST (residual V) n = Renewal.gapLST (onReal W) n
  rw [onReal_transform]
  cases n with
  | zero => simp [lst,Renewal.gapLST]
  | succ n =>
    have ht : 0 < ((n+1:ℕ):ℝ) := by positivity
    rw [residual_lst V hv hm ht]
    exact (decomposition W B V h O ordinary ht hs hv hm stable).symm

end LeanQueueingTheory.Queue.VacationWorkload

import LeanQueueingTheory.Queue.VacationDecomposition

/-! # The waiting-time decomposition with standby between vacations

The extra delay is zero at a standby observation and is a residual vacation
at a vacation observation. Their respective weights are proportional to the
stationary standby fraction and the fraction of time occupied by vacations.
-/
namespace LeanQueueingTheory.Queue.VacationWorkload
open MeasureTheory ProbabilityTheory Set Real ContinuousTime StationaryWorkload
open scoped NNReal ENNReal
variable (V : Measure ℝ≥0) [IsProbabilityMeasure V]

noncomputable def extraDelay (p d : ℝ≥0) := (p/(p+d)) • Measure.dirac (0:ℝ)
  + (d/(p+d)) • residual V

theorem extra_probability (p d : ℝ≥0) (h : 0 < p+d)
    (hv : Integrable (fun x : ℝ≥0 => (x:ℝ)) V) (hm : 0 < mean V) :
    IsProbabilityMeasure (extraDelay V p d) := by
  let := residual_probability V hv hm
  constructor
  simp only [extraDelay,Measure.add_apply,Measure.smul_apply,measure_univ,ENNReal.smul_def,
    smul_eq_mul,mul_one,←ENNReal.coe_add,←add_div,div_self h.ne',ENNReal.coe_one]

omit [IsProbabilityMeasure V] in
theorem extra_supported (p d : ℝ≥0) : ∀ᵐ x ∂extraDelay V p d, 0≤x := by
  apply ae_add_measure_iff.mpr
  exact ⟨Measure.ae_smul_measure (by simp : ∀ᵐ x ∂Measure.dirac (0:ℝ), 0≤x) _, Measure.ae_smul_measure (residual_supported V) _⟩

theorem extra_transform (p d : ℝ≥0) (hv : Integrable (fun x : ℝ≥0 => (x:ℝ)) V)
    (hm : 0 < mean V) {t : ℝ} (ht : 0<t) :
    Renewal.gapLST (extraDelay V p d) t =
      (p:ℝ)/(p+d)+(d:ℝ)/(p+d)*((1-lst V t)/(t*mean V)) := by
  let := residual_probability V hv hm
  have hi : Integrable (fun x : ℝ => exp (-t*x)) (residual V) := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [residual_supported V] with x hx
    simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hx
  rw [Renewal.gapLST,extraDelay,integral_add_measure (integrable_dirac (by simp)).smul_measure_nnreal
    hi.smul_measure_nnreal, integral_smul_nnreal_measure,integral_smul_nnreal_measure,integral_dirac]
  simp only [mul_zero,exp_zero,NNReal.smul_def,smul_eq_mul,mul_one,NNReal.coe_div,NNReal.coe_add]
  rw [show (∫ x, exp (-t*x) ∂residual V)=_ from residual_lst V hv hm ht]

variable (W B O : Measure ℝ≥0) [IsProbabilityMeasure W] [IsProbabilityMeasure B] [IsProbabilityMeasure O]

/-- Any stationary policy with the indicated service-jump, vacation-start
and standby intensities has the independent-sum law. Both single and repeated
vacations occur as boundary cases of these intensities. -/
theorem standby_sum (r u p : ℝ≥0) (h : WithStandby W B V r u p)
    (ordinary : StationaryWorkload.Stationary O B r) (hs : Integrable (fun b : ℝ≥0 => (b:ℝ)) B)
    (hv : Integrable (fun b : ℝ≥0 => (b:ℝ)) V) (hm : 0 < mean V) (stable : (r:ℝ)*mean B < 1) :
    let d := u * (mean V).toNNReal
    HasLaw (fun z : ℝ≥0 × ℝ => (z.1:ℝ)+z.2) (onReal W) (O.prod (extraDelay V p d)) ∧
      IndepFun (fun z : ℝ≥0 × ℝ => (z.1:ℝ)) Prod.snd (O.prod (extraDelay V p d)) := by
  intro d
  have hd : (d:ℝ) = (u:ℝ)*mean V := by simp [d,Real.coe_toNNReal _ hm.le]
  have norm := standby_rate W B V h hs hv
  have hpos : 0 < p+d := by exact_mod_cast (show 0 < (p:ℝ)+(d:ℝ) by rw [hd,norm]; linarith)
  let := extra_probability V p d hpos hv hm
  let D := extraDelay V p d
  let P := O.prod D
  let add := fun z : ℝ≥0 × ℝ => (z.1:ℝ)+z.2
  have hadd : Measurable add := by dsimp [add]; fun_prop
  have hn : ∀ᵐ x ∂P.map add, 0 ≤ x := by
    apply (ae_map_iff hadd.aemeasurable measurableSet_Ici).mpr
    exact (measurePreserving_snd (μ := O) (ν := D)).quasiMeasurePreserving.ae
      (extra_supported V p d) |>.mono fun z hz => add_nonneg z.1.coe_nonneg hz
  refine ⟨⟨hadd.aemeasurable,?_⟩,indepFun_prod (X := ((↑) : ℝ≥0 → ℝ)) (Y := @id ℝ) (by fun_prop) measurable_id⟩
  let := Measure.isProbabilityMeasure_map (μ := P) hadd.aemeasurable
  apply Probability.LaplaceUniqueness.ext hn (supported W)
  intro n
  rw [integral_map hadd.aemeasurable (by fun_prop)]
  simp only [add,mul_add,neg_add,Real.exp_add]
  rw [integral_prod_mul (fun x : ℝ≥0 => exp (-((n:ℝ)*x))) (fun y : ℝ => exp (-((n:ℝ)*y)))]
  simp only [← neg_mul]
  change lst O n * Renewal.gapLST D n = Renewal.gapLST (onReal W) n
  rw [onReal_transform]
  cases n with
  | zero => simp [lst,Renewal.gapLST]
  | succ n =>
    let t : ℝ := (n+1:ℕ)
    have ht : 0<t := by dsimp [t]; positivity
    change lst O t * Renewal.gapLST (extraDelay V p d) t = lst W t
    rw [extra_transform V p d hv hm ht, hd]
    have den := standby_balance W B V h ht.le
    have base := transform_balance O B ordinary ht.le
    rw [idle O B ordinary hs,←norm] at base
    have ne : t-r+r*lst B t ≠ 0 := fun hh => by
      rw [hh,mul_zero,norm] at base
      exact (mul_pos ht (sub_pos.mpr stable)).ne' base.symm
    apply mul_right_cancel₀ ne
    rw [mul_right_comm,base,den]
    have tot : 0 < (p:ℝ)+(u:ℝ)*mean V := norm ▸ sub_pos.mpr stable
    field_simp [ht.ne',hm.ne',tot.ne']

end LeanQueueingTheory.Queue.VacationWorkload

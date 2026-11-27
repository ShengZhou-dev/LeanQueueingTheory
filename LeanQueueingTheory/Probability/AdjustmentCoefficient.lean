import LeanQueueingTheory.Probability.CramerDual

/-! # Adjustment coefficients and optimal excursion lengths (§8.2.2) -/
namespace LeanQueueingTheory.Probability.LargeDeviations
open MeasureTheory ProbabilityTheory Set Real Filter Cramer
open scoped Topology ENNReal
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

def Feasible (μ : Measure ℝ) (C t : ℝ) : Prop :=
  0 < t ∧ Integrable (fun u : ℝ => exp (t*u)) μ ∧ cgf id μ t < t*C

/-- The supremum is taken on the nonnegative half-line. Its value is zero
if every positive exponential moment is infinite. -/
def adjustment (μ : Measure ℝ) (C : ℝ) : EReal :=
  max 0 (⨆ t : {t : ℝ // Feasible μ C t}, (t.val : EReal))

def excursionCost (μ : Measure ℝ) (C : ℝ) : EReal :=
  ⨅ a : {v : ℝ // 0 < v}, (a.val : EReal) * rate id μ (C+1/a.val)

omit [IsProbabilityMeasure μ] in
theorem le_adjustment {C t : ℝ} (h : Feasible μ C t) : (t:EReal) ≤ adjustment μ C :=
  (le_iSup (fun t : {t : ℝ // Feasible μ C t} => (t.val:EReal)) ⟨t,h⟩).trans (le_max_right _ _)

private def scaleIso (a : ℝ) (ha : 0 < a) : EReal ≃o EReal where
  toFun z := (a:EReal)*z
  invFun z := ((a⁻¹:ℝ):EReal)*z
  left_inv z := by dsimp only; rw [←mul_assoc,←EReal.coe_mul,inv_mul_cancel₀ ha.ne',EReal.coe_one,one_mul]
  right_inv z := by dsimp only; rw [←mul_assoc,←EReal.coe_mul,mul_inv_cancel₀ ha.ne',EReal.coe_one,one_mul]
  map_rel_iff' := by
    intro u v
    constructor
    · intro h
      change (a:EReal)*u ≤ (a:EReal)*v at h
      have h' := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr ha.le))
      simpa only [←mul_assoc,←EReal.coe_mul,inv_mul_cancel₀ ha.ne',EReal.coe_one,one_mul] using h'
    · exact fun h => mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr ha.le)

/-- Only nonnegative finite-moment tilts contribute above the mean. This
gives (8.2.12) for each duration, even at an infinite value. -/
theorem duration_sup {C a : ℝ} (hi : Integrable id μ) (stable : (∫ u, u ∂μ) ≤ C) (ha : 0 < a) :
    (a:EReal)*rate id μ (C+1/a) = ⨆ t : {t : Tilt μ // 0 ≤ t.val},
      ((t.val.val*(C*a+1)-a*cgf id μ t.val : ℝ):EReal) := by
  let z : Tilt μ := ⟨0,by simp⟩
  let S := fun t : {t : Tilt μ // 0 ≤ t.val} => ((t.val.val*(C*a+1)-a*cgf id μ t.val : ℝ):EReal)
  have zero : (0:EReal) ≤ ⨆ t, S t := by
    apply le_trans _ (le_iSup S ⟨z,le_rfl⟩)
    simp [S,z]
  have val (t : Tilt μ) : a*(t.val*(C+1/a)-cgf id μ t) = t.val*(C*a+1)-a*cgf id μ t := by
    field_simp
  have e := (scaleIso a ha).map_iSup (fun t : Tilt μ => ((t.val*(C+1/a)-cgf id μ t : ℝ):EReal))
  change (a:EReal)*rate id μ (C+1/a) = ⨆ t : Tilt μ, (a:EReal)*((t.val*(C+1/a)-cgf id μ t : ℝ):EReal) at e
  rw [e]; simp_rw [←EReal.coe_mul,val]
  refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun t => le_iSup (fun s : Tilt μ => ((s.val*(C*a+1)-a*cgf id μ s : ℝ):EReal)) t.val)
  by_cases ht : 0 ≤ t.val
  · exact le_iSup S ⟨t,ht⟩
  · apply le_trans _ zero
    rw [←val,EReal.coe_nonpos]
    apply mul_nonpos_of_nonneg_of_nonpos ha.le
    have higher : (∫ u, u ∂μ) ≤ C+1/a := by linarith [one_div_pos.mpr ha]
    exact sub_nonpos.mpr ((mul_le_mul_of_nonpos_left higher (le_of_not_ge ht)).trans (mean_support hi t))

private theorem adjustment_le_cost (C : ℝ) : adjustment μ C ≤ excursionCost μ C := by
  apply le_iInf
  intro a
  apply max_le (mul_nonneg (EReal.coe_nonneg.mpr a.property.le) (rate_nonneg ..))
  apply iSup_le
  intro t
  have h := mul_le_mul_of_nonneg_left (fenchel_bound (X := id) t.property.2.1 (C+1/a.val))
    (EReal.coe_nonneg.mpr a.property.le)
  apply le_trans _ h
  rw [←EReal.coe_mul,EReal.coe_le_coe_iff]
  have eq : a.val*(t.val*(C+1/a.val)-cgf id μ t.val) = t.val+a.val*(t.val*C-cgf id μ t.val) := by
    field_simp [a.property.ne']; ring
  rw [eq]; linarith [mul_nonneg a.property.le (sub_nonneg.mpr t.property.2.2.le)]

/-- Primal/dual equality (8.2.13). No positive root, maximizing tilt or
minimizing duration is required. The heavy-tailed and bounded-input
endpoints are represented by zero and positive infinity respectively. -/
theorem excursion_duality {C : ℝ} (stable : (∫ u, u ∂μ) < C) :
    excursionCost μ C = adjustment μ C := by
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun t ht => ?_) (adjustment_le_cost C)
  have tp : 0 < t := EReal.coe_pos.mp ((le_max_left _ _ : (0:EReal) ≤ adjustment μ C).trans_lt ht)
  have witness : ∃ k, exp (t*C) < mgf id (cut μ k) t := by
    by_contra! none
    obtain ⟨hi,weak⟩ := of_cut_mgf_le none
    obtain ⟨s,lo,st⟩ := EReal.exists_between_coe_real ht
    have sp : 0 < s := EReal.coe_pos.mp ((le_max_left _ _ : (0:EReal) ≤ adjustment μ C).trans_lt lo)
    have st' := EReal.coe_lt_coe_iff.mp st
    exact lo.not_ge (le_adjustment ⟨sp,integrable_exp_mul_of_nonneg_of_le (X := id) hi sp.le st'.le,
      strict_before stable hi weak sp st'⟩)
  obtain ⟨k,hk⟩ := witness
  have nz : cut μ k ≠ 0 := by
    intro h; rw [h,mgf_zero_measure] at hk
    exact (exp_pos _).not_gt hk
  let : NeZero (cut μ k) := ⟨nz⟩
  rw [←exp_cgf (X := id) (cut_integrable μ k t),Real.exp_lt_exp] at hk
  obtain ⟨y,hy⟩ := cut_support k nz t
  have nonneg := (rate_nonneg id μ y).trans hy
  have hcy : C < y := by
    rw [EReal.coe_nonneg] at nonneg
    exact lt_of_mul_lt_mul_left (by linarith : t*C < t*y) tp.le
  let a := (y-C)⁻¹
  have ap : 0 < a := inv_pos.mpr (sub_pos.mpr hcy)
  have recover : C+1/a = y := by simp [a]
  apply (iInf_le (fun a : {v : ℝ // 0 < v} => (a.val:EReal)*rate id μ (C+1/a.val)) ⟨a,ap⟩).trans
  change (a:EReal)*rate id μ (C+1/a) ≤ (t:EReal)
  rw [recover]
  apply (mul_le_mul_of_nonneg_left hy (EReal.coe_nonneg.mpr ap.le)).trans
  rw [← EReal.coe_mul,EReal.coe_le_coe_iff]
  change (y-C)⁻¹*(t*y-_) ≤ t
  rw [←div_eq_inv_mul,div_le_iff₀ (sub_pos.mpr hcy)]
  linarith

end
end LeanQueueingTheory.Probability.LargeDeviations

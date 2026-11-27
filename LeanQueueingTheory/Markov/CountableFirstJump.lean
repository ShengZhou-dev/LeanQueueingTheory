import LeanQueueingTheory.Markov.CountableStationarity
import LeanQueueingTheory.Probability.Exponential

/-! # Exponential holding and the destination of the first genuine jump -/
namespace LeanQueueingTheory.Markov.CountableGenerator
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
variable (C : CountableGenerator)

def moves (i k : ℕ) := if k=i then 0 else C.Q i k

theorem moves_nonneg (i k : ℕ) : 0≤C.moves i k := by
  by_cases e : k=i
  · simp [moves,e]
  · rw [moves,if_neg e]; exact C.off i k (Ne.symm e)

theorem total_exit (i : ℕ) : HasSum (C.moves i) (-C.Q i i) := by
  have h := (C.row i).sub (hasSum_pi_single i (C.Q i i))
  rw [zero_sub] at h
  apply h.congr_fun; intro k
  by_cases e : k=i <;> simp [moves,e]

noncomputable def destination (i : ℕ) (h : 0 < -C.Q i i) : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal (C.moves i k/(-C.Q i i)),by
    have s := (C.total_exit i).div_const (-C.Q i i)
    rw [div_self h.ne'] at s
    apply ENNReal.summable.hasSum_iff.mpr
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (C.moves_nonneg i k) h.le) s.summable,
      s.tsum_eq,ENNReal.ofReal_one]⟩

theorem first_mark (i : ℕ) (h : 0 < -C.Q i i) (k : ℕ) {u : ℝ} (hu : 0≤u) :
    ((expMeasure (-C.Q i i)).prod (C.destination i h).toMeasure).real (Ioi u ×ˢ {k}) =
      Real.exp (C.Q i i*u)*(C.moves i k/(-C.Q i i)) := by
  let := isProbabilityMeasure_expMeasure h
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change (expMeasure _).real _* (ENNReal.ofReal _).toReal=_
  rw [ENNReal.toReal_ofReal (div_nonneg (C.moves_nonneg i k) h.le),Probability.Exponential.survival h hu]
  simp

theorem first_jump {t : ℝ} (ht : 0≤t) (i j : ℕ) :
    C.prob t i j = Real.exp (C.Q i i*t)*(if i=j then 1 else 0) +
      ∫ u in (0:ℝ)..t, Real.exp (C.Q i i*u)*(∑' k,C.moves i k*C.prob (t-u) k j) := by
  let g := fun u => ∑' k,C.moves i k*C.prob u k j
  let h := fun u => Real.exp (C.Q i i*(t-u))
  have bound (k : ℕ) {u : ℝ} (hu : 0≤u) : ‖C.moves i k*C.prob u k j‖ ≤ C.moves i k := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (C.moves_nonneg ..) (C.prob_bounds hu ..).1)]
    exact mul_le_of_le_one_right (C.moves_nonneg ..) (C.prob_bounds hu ..).2
  have gc : ContinuousOn g (Ici 0) := continuousOn_tsum (fun k => continuousOn_const.mul (C.prob_continuous k j))
    (C.total_exit i).summable (fun k _ hu => bound k hu)
  have hc : Continuous h := Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have split {u : ℝ} (hu : 0≤u) : (∑' k,C.Q i k*C.prob u k j) = C.Q i i*C.prob u i j+g u := by
    have B := (C.total_exit i).summable.of_norm_bounded (fun k => bound k hu)
    have S := (hasSum_pi_single i (C.Q i i*C.prob u i j)).add B.hasSum
    apply HasSum.tsum_eq
    apply S.congr_fun; intro k
    by_cases e : k=i <;> simp [moves,e]
  have der (u : ℝ) (hu : u ∈ Ioo 0 t) :
      HasDerivAt (fun x => h x*C.prob x i j) (h u*g u) u := by
    have hd : HasDerivAt h (h u*(C.Q i i*(-1))) u := by
      simpa [h] using ((((hasDerivAt_id u).const_sub t).const_mul (C.Q i i)).exp)
    have he := hd.mul ((C.backward hu.1.le i j).hasDerivAt (Ici_mem_nhds hu.1))
    rw [split hu.1.le] at he
    convert! he using 1; ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((hc.continuousOn.mul (C.prob_continuous i j)).mono Icc_subset_Ici_self) der
    (((hc.continuousOn.mul gc).mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable)
  have reflected := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := t) (fun u => h u*g u) t
  simp only [sub_self,sub_zero] at reflected
  simp only [h,Pi.mul_apply,sub_sub_cancel,sub_self,mul_zero,Real.exp_zero,one_mul,sub_zero,C.prob_zero] at reflected e
  change _ = _ + ∫ u in (0:ℝ)..t, Real.exp (C.Q i i*u)*g (t-u)
  linarith

end LeanQueueingTheory.Markov.CountableGenerator

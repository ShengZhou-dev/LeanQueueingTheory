import LeanQueueingTheory.Markov.CountableStationarity
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Stationarity for unbounded countable generators with finite mean jump rate

Absolute summability of the stationary weighted generator permits differentiation
of the backward equation under the sum. This proves invariance for the minimal
transition law, even before nonexplosion has been established.
-/
namespace LeanQueueingTheory.Markov.CountableGenerator
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option backward.isDefEq.respectTransparency false
variable (C : CountableGenerator) (w : ℕ → ℝ) (positive : ∀ i,0≤w i) (norm : Summable w)
  (mean : Summable (fun ik : ℕ × ℕ => |w ik.1*C.Q ik.1 ik.2|))
  (flux : ∀ k,HasSum (fun i => w i*C.Q i k) 0)

set_option maxHeartbeats 800000 in
include positive norm mean flux in
theorem weighted_column (j : ℕ) {t : ℝ} (ht : 0≤t) : ∑' i,w i*C.prob t i j=w j := by
  let F (i : ℕ) (s : ℝ) := w i*C.prob s i j
  let A (i k : ℕ) := w i*C.Q i k
  let D (i : ℕ) (s : ℝ) := ∑' k,A i k*C.prob s k j
  let B (i : ℕ) := ∑' k,|A i k|
  have bound (u : ℝ) {s : ℝ} (hs : 0≤s) (k : ℕ) : ‖u*C.prob s k j‖≤|u| := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (C.prob_bounds hs k j).1]
    exact mul_le_of_le_one_right (abs_nonneg u) (C.prob_bounds hs k j).2
  have series := (summable_prod_of_nonneg (f := fun ik : ℕ × ℕ => |A ik.1 ik.2|) (fun _ => abs_nonneg _)).mp mean
  have Dbound (i : ℕ) {s : ℝ} (hs : 0≤s) : ‖D i s‖≤B i :=
    (norm_tsum_le_tsum_norm ((series.1 i).of_norm_bounded (fun k => bound _ hs k)).norm).trans
      (((series.1 i).of_norm_bounded (fun k => bound _ hs k)).norm.tsum_le_tsum (fun k => bound _ hs k) (series.1 i))
  have deriv (i : ℕ) (s : ℝ) (hs : s∈Ioi 0) : HasDerivAt (F i) (D i s) s := by
    have d := ((C.backward hs.le i j).hasDerivAt (Ici_mem_nhds hs)).const_mul (w i)
    simpa only [F,D,A,mul_assoc,tsum_mul_left] using d
  have Fbound (i : ℕ) {s : ℝ} (hs : 0≤s) : ‖F i s‖≤w i := (bound _ hs i).trans_eq (abs_of_nonneg (positive i))
  have cont : ContinuousOn (fun s => ∑' i,F i s) (Ici 0) :=
    continuousOn_tsum (fun i => continuousOn_const.mul (C.prob_continuous i j)) norm (fun i _ hs => Fbound i hs)
  have total {s : ℝ} (hs : 0<s) : HasDerivAt (fun u => ∑' i,F i u) 0 s := by
    have der := hasDerivAt_tsum_of_isPreconnected (g := F) (g' := D) series.2 isOpen_Ioi isPreconnected_Ioi deriv
      (fun i _ hz => Dbound i hz.le) hs (norm.of_norm_bounded (fun i => Fbound i hs.le)) hs
    have joint : Summable (fun ik : ℕ × ℕ => A ik.1 ik.2*C.prob s ik.2 j) := mean.of_norm_bounded (fun ik => bound _ hs.le _)
    have z : (∑' i,D i s)=0 := by
      unfold D; rw [← joint.tsum_comm]
      simp only [tsum_mul_right,show ∀ k,∑' i,A i k=0 from fun k => (flux k).tsum_eq,zero_mul,tsum_zero]
    rwa [z] at der
  have initial : ∑' i,F i 0=w j := by simp [F,C.prob_zero,mul_ite,tsum_ite_eq]
  rcases eq_or_lt_of_le ht with eq|ht
  · subst t; exact initial
  have ⟨_,_,slope⟩ := exists_hasDerivAt_eq_slope (fun s => ∑' i,F i s) (fun _ => 0) ht (cont.mono Icc_subset_Ici_self) (fun _ hs => total hs.1)
  rw [sub_zero,eq_div_iff ht.ne',zero_mul,eq_comm,sub_eq_zero,initial] at slope
  exact slope

theorem invariant_of_finite_rate (π : Measure ℕ) [IsProbabilityMeasure π]
    (mean : Summable (fun ik : ℕ × ℕ => |π.real {ik.1}*C.Q ik.1 ik.2|))
    (flux : ∀ k,HasSum (fun i => π.real {i}*C.Q i k) 0) (t : ℝ≥0) : (C.transition t).Invariant π := by
  have summ : Summable (fun i => π.real {i}) :=
    ENNReal.summable_toReal (f := fun i : ℕ => π {i}) (by
      change ∑' i,π.toPMF i≠∞; rw [π.toPMF.tsum_coe]; exact ENNReal.one_ne_top)
  apply Measure.ext_of_singleton; intro j
  rw [Measure.bind_apply (measurableSet_singleton _) (C.transition t).aemeasurable,lintegral_countable']
  simp_rw [C.atom]
  have h := C.weighted_column (fun i => π.real {i}) (fun _ => measureReal_nonneg) summ mean flux j t.coe_nonneg
  have conv (i : ℕ) : ENNReal.ofReal (π.real {i}*C.prob t i j)=C.entry t i j*π {i} := by
    rw [ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal,prob,ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.le_tsum j).trans (C.row_le t.coe_nonneg i))),mul_comm]
  rw [← ofReal_measureReal (μ := π) (s := {j}),← h,ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg measureReal_nonneg (C.prob_bounds t.coe_nonneg i j).1)
    (summ.of_nonneg_of_le (fun i => mul_nonneg measureReal_nonneg (C.prob_bounds t.coe_nonneg i j).1)
      (fun i => mul_le_of_le_one_right measureReal_nonneg (C.prob_bounds t.coe_nonneg i j).2))]
  simp_rw [conv]

end LeanQueueingTheory.Markov.CountableGenerator

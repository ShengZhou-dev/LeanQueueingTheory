import LeanQueueingTheory.Probability.CramerSample
import Mathlib.Probability.Distributions.Uniform

/-! # A limiting cumulant alone does not imply the open-set LDP lower bound

A fair bit is drawn just once and repeated in every slot. Every real tilt
has a finite limiting cumulant, while an open interval around one half has
zero probability at every positive sample size (discussion on p. 274).
-/
namespace LeanQueueingTheory.Probability.LargeDeviations.PersistentSource
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section
def P : Measure (Fin 2) := (PMF.uniformOfFintype (Fin 2)).toMeasure
instance : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
def bit (i : Fin 2) : ℝ := i.val
def total (n : ℕ) (i : Fin 2) := ∑ _j : Fin n, bit i

private theorem mgf_total (n : ℕ) (t : ℝ) : mgf (total n) P t = (1+exp ((n:ℝ)*t))/2 := by
  rw [mgf,integral_fintype .of_finite]
  simp [total,bit,measureReal_def,P,PMF.uniformOfFintype_apply,Fin.sum_univ_two]
  ring_nf

private theorem bounds (n : ℕ) (t : ℝ) :
    (n:ℝ)*max 0 t-log 2 ≤ cgf (total n) P t ∧ cgf (total n) P t ≤ (n:ℝ)*max 0 t := by
  rw [cgf,mgf_total,←exp_le_exp (x := _-_),←exp_le_exp (y := (n:ℝ)*max 0 t),
    exp_log (by positivity),exp_sub,exp_log (by norm_num : (0:ℝ)<2)]
  rcases le_total t 0 with ht | ht
  · rw [max_eq_left ht,mul_zero,exp_zero]
    have b := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ht)
    constructor <;> linarith [exp_pos ((n:ℝ)*t)]
  · rw [max_eq_right ht]
    have b := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) ht)
    constructor <;> linarith

theorem limiting_cumulant (t : ℝ) :
    Tendsto (fun n : ℕ => cgf (total n) P t/(n:ℝ)) atTop (𝓝 (max 0 t)) := by
  have lim := (tendsto_const_nhds (x := log 2)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => max 0 t-log 2/(n:ℝ))
    (h := fun _ => max 0 t) (by simpa using tendsto_const_nhds.sub lim) tendsto_const_nhds
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n (hn : 0<n)
    have pos : 0<(n:ℝ) := by exact_mod_cast hn
  · apply (le_div_iff₀ pos).mpr
    rw [sub_mul,div_mul_cancel₀ _ pos.ne',mul_comm]
    exact (bounds n t).1
  · exact (div_le_iff₀ pos).mpr (by simpa [mul_comm] using (bounds n t).2)

def dual (x : ℝ) : EReal := ⨆ t : ℝ, ((t*x-max 0 t:ℝ):EReal)
theorem dual_zero {x : ℝ} (hx : x ∈ Icc 0 1) : dual x = 0 := by
  unfold dual
  apply le_antisymm
  · apply iSup_le; intro t
    apply EReal.coe_nonpos.mpr (sub_nonpos.mpr ?_)
    rcases le_total t 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h hx.1).trans (le_max_left _ _)
    · exact (by simpa using mul_le_mul_of_nonneg_left hx.2 h : t*x≤t).trans (le_max_right _ _)
  · simpa only [zero_mul,max_self,sub_zero,EReal.coe_zero] using (le_iSup (fun t : ℝ => ((t*x-max 0 t:ℝ):EReal)) 0)

def middle := Ioo (1/4:ℝ) (3/4)
theorem open_lower_fails :
    ¬ (-(⨅ x : middle, dual x) ≤ liminf (fun n : ℕ =>
      logScale (P {i | Cramer.average n (fun _ => bit i) ∈ middle}) n) atTop) := by
  have zero : ∀ x : middle, dual x = 0 := fun x => dual_zero (by obtain ⟨a,b⟩ := x.property; constructor <;> linarith)
  let : Nonempty middle := ⟨⟨1/2,by constructor <;> norm_num⟩⟩
  have lim : Tendsto (fun n : ℕ => logScale (P {i | Cramer.average n (fun _ => bit i) ∈ middle}) n) atTop (𝓝 ⊥) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n (hn : 0<n)
    have pos : 0<(n:ℝ) := by exact_mod_cast hn
    have empty : {i | Cramer.average n (fun _ => bit i) ∈ middle} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro i
      fin_cases i <;> norm_num [Cramer.average,bit,middle,pos.ne']
    simp [empty,logScale,EReal.coe_mul_bot_of_pos (inv_pos.mpr pos)]
  rw [lim.liminf_eq]; simp [zero]

end
end LeanQueueingTheory.Probability.LargeDeviations.PersistentSource

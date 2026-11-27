import LeanQueueingTheory.Queue.RandomServiceCycles
import LeanQueueingTheory.Queue.FiniteDepartureLimit

/-! # The strictly subunit GI/M/s root for general renewal gaps

Factoring the generating-function equation through a finite geometric
sum avoids differentiability assumptions and allows atoms in the gap law.
-/
namespace LeanQueueingTheory.Queue.RenewalRoot
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
variable (P : Measure ℕ) [IsProbabilityMeasure P]

noncomputable def pgf (z : ℝ) := ∫ n,z^n ∂P
noncomputable def geometric (z : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n,z^i
noncomputable def slope (z : ℝ) := ∫ n,geometric z n ∂P

private theorem power_bound {z : ℝ} (hz : z ∈ Icc 0 1) (n : ℕ) : ‖z^n‖≤1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz.1 _)]; exact pow_le_one₀ hz.1 hz.2

private theorem sum_bound {z : ℝ} (hz : z ∈ Icc 0 1) (n : ℕ) : ‖geometric z n‖≤(n:ℝ) := by
  calc
    _ ≤ ∑ i ∈ Finset.range n,‖z^i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range n,(1:ℝ) := Finset.sum_le_sum (fun _ _ => power_bound hz _)
    _ = _ := by simp

theorem pgf_continuous : ContinuousOn (pgf P) (Icc 0 1) :=
  continuousOn_of_dominated (fun _ _ => Measurable.of_discrete.aestronglyMeasurable)
    (fun _ hz => ae_of_all _ (power_bound hz)) (integrable_const 1) (ae_of_all _ fun _ => (continuous_id.pow _).continuousOn)

variable (mean : Integrable (fun n : ℕ => (n:ℝ)) P)
include mean

omit [IsProbabilityMeasure P] in
theorem slope_continuous : ContinuousOn (slope P) (Icc 0 1) :=
  continuousOn_of_dominated (fun _ _ => Measurable.of_discrete.aestronglyMeasurable)
    (fun _ hz => ae_of_all _ (sum_bound hz)) mean (ae_of_all _ fun _ => by unfold geometric; fun_prop)

omit mean in
theorem factor {z : ℝ} (hz : z ∈ Icc 0 1) : (1-z)*slope P z=1-pgf P z := by
  have int : Integrable (fun n : ℕ => z^n) P :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ (power_bound hz))
  rw [slope,←integral_const_mul]; simp only [geometric,mul_neg_geom_sum,integral_sub (integrable_const _) int,
    integral_const,probReal_univ,one_smul,pgf]

omit mean in
theorem endpoints : slope P 0=1-P.real {0} ∧ slope P 1=∫ n : ℕ,(n:ℝ) ∂P := by
  have h (n : ℕ) : geometric 0 n=({0}ᶜ : Set ℕ).indicator (fun _ => (1:ℝ)) n := by
    cases n with
    | zero => simp [geometric]
    | succ m => simp [geometric,Finset.sum_range_succ',Set.indicator]
  constructor
  · simp only [slope,h]; exact (integral_indicator_one (measurableSet_singleton 0).compl).trans (probReal_compl_eq_one_sub (measurableSet_singleton 0))
  · simp [slope,geometric]

variable (super : 1 < ∫ n : ℕ,(n:ℝ) ∂P)
include super

private theorem large_positive : 0<P (Ici 2) := by
  by_contra! no
  have ae : ∀ᵐ n ∂P,n≤1 := by
    rw [ae_iff]; exact le_antisymm (le_trans (measure_mono (fun n h => by change 2≤n; change ¬n≤1 at h; omega)) no) bot_le
  have le := integral_mono_ae mean (integrable_const (1:ℝ)) (ae.mono fun n h => show (n:ℝ)≤1 by exact_mod_cast h)
  simp at le; linarith

theorem strict : StrictMonoOn (slope P) (Icc 0 1) := by
  intro x hx y hy lt
  have h (n : ℕ) : geometric x n ≤ geometric y n := Finset.sum_le_sum (fun _ _ => pow_le_pow_left₀ hx.1 lt.le _)
  have ltSum {n : ℕ} (hn : 2≤n) : geometric x n<geometric y n := by
    apply Finset.sum_lt_sum (fun _ _ => pow_le_pow_left₀ hx.1 lt.le _)
    exact ⟨1,Finset.mem_range.mpr (by omega),by simpa using lt⟩
  have int {z : ℝ} (hz : z ∈ Icc 0 1) : Integrable (geometric z) P :=
    mean.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ (sum_bound hz))
  have positive : 0<∫ n,geometric y n-geometric x n ∂P := by
    apply (integral_pos_iff_support_of_nonneg (fun n => sub_nonneg.mpr (h n)) ((int hy).sub (int hx))).mpr
    exact (large_positive P mean super).trans_le (measure_mono fun n hn => (sub_pos.mpr (ltSum hn)).ne')
  rw [integral_sub (int hy) (int hx)] at positive; exact sub_pos.mp positive

theorem unique_root (zeroAtom : 0<P.real {0}) : ∃! z : ℝ,z ∈ Ioo 0 1 ∧ pgf P z=z := by
  have left : slope P 0<1 := by rw [(endpoints P).1]; linarith
  have right : 1<slope P 1 := (endpoints P).2 ▸ super
  obtain ⟨z,hz,one⟩ := intermediate_value_Icc (zero_le_one' ℝ) (slope_continuous P mean) (show 1∈Icc _ _ from ⟨left.le,right.le⟩)
  have inside : z∈Ioo 0 1 := ⟨lt_of_le_of_ne hz.1 (fun e => by subst z; linarith),lt_of_le_of_ne hz.2 (fun e => by subst z; linarith)⟩
  refine ⟨z,⟨inside,?_⟩,?_⟩
  · have f:=factor P hz; rw [one,mul_one] at f; linarith
  · rintro a ⟨ha,fix⟩
    have f:=factor P ⟨ha.1.le,ha.2.le⟩; rw [fix] at f
    have eq : slope P a=1 := sub_eq_zero.mp ((mul_eq_zero.mp (show (1-a)*(slope P a-1)=0 by rw [mul_sub,f,mul_one,sub_self])).resolve_left (sub_pos.mpr ha.2).ne')
    exact (strict P mean super).injOn ⟨ha.1.le,ha.2.le⟩ hz (eq.trans one.symm)

end LeanQueueingTheory.Queue.RenewalRoot

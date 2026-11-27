import LeanQueueingTheory.Queue.RenewalServers
import LeanQueueingTheory.Queue.RenewalIteration
import Mathlib.Probability.Distributions.Geometric

/-! # Censoring the geometric GI/M/s tail to a single finite boundary state -/
namespace LeanQueueingTheory.Queue.RenewalServers
open MeasureTheory ProbabilityTheory Set Matrix Markov
open scoped ENNReal NNReal
variable {z : ℝ} (hz : z∈Ioo 0 1)

def success : unitInterval := ⟨1-z,(sub_pos.mpr hz.2).le,by linarith [hz.1]⟩
noncomputable def excess := geometricMeasure (success hz)
instance : IsProbabilityMeasure (excess hz) := inferInstanceAs (IsProbabilityMeasure (geometricMeasure _))

theorem excess_mass (n : ℕ) : excess hz {n}=ENNReal.ofReal (1-z)*(ENNReal.ofReal z)^n := by
  have pos : success hz≠0 := fun h => (sub_pos.mpr hz.2).ne' (congrArg Subtype.val h)
  rw [excess,geometricMeasure_singleton pos]; change ENNReal.ofReal ((1-(1-z))^n*(1-z))=_
  rw [sub_sub_cancel,ENNReal.ofReal_mul (pow_nonneg hz.1.le _),ENNReal.ofReal_pow hz.1.le,mul_comm]

def clip (b n : ℕ) : Fin (b+1) := ⟨min b n,by omega⟩

noncomputable def expand (b : ℕ) : Kernel (Fin (b+1)) ℕ where
  toFun i := if i=Fin.last b then (excess hz).map (b+·) else Measure.dirac i.val
  measurable' := Measurable.of_discrete

instance (b : ℕ) : IsMarkovKernel (expand hz b) where
  isProbabilityMeasure i := by
    change IsProbabilityMeasure (if i=Fin.last b then _ else _)
    split
    · exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
    · infer_instance

theorem clip_expand (b : ℕ) : (expand hz b).map (clip b)=Kernel.id := by
  ext i D hD
  rw [Kernel.map_apply' _ Measurable.of_discrete _ hD,Kernel.id_apply]
  change (if i=Fin.last b then (excess hz).map (b+·) else Measure.dirac i.val) _=_
  by_cases h : i=Fin.last b
  · subst i; simp only [if_true]; rw [Measure.map_apply Measurable.of_discrete (Measurable.of_discrete hD)]
    have const (a : ℕ) : clip b (b+a)=Fin.last b := Fin.ext (by simp [clip])
    by_cases h : Fin.last b ∈ D <;> simp [preimage,const,h,Measure.dirac_apply' _ hD,Set.indicator]
  · rw [if_neg h,Measure.dirac_apply' _ (Measurable.of_discrete hD),Measure.dirac_apply' _ hD]
    have eq : clip b i.val=i := Fin.ext (min_eq_right (Nat.le_of_lt_succ i.isLt))
    by_cases hi : i∈D
    · rw [indicator_of_mem (show i.val∈clip b ⁻¹' D from (show clip b i.val∈D by rwa [eq])),indicator_of_mem hi]; rfl
    · exact (indicator_of_notMem (show i.val∉clip b ⁻¹' D from (show clip b i.val∉D by rwa [eq])) _).trans (indicator_of_notMem hi _).symm

theorem high_expand (b m : ℕ) (i : Fin (b+1)) :
    expand hz b i {b+m}=if i=Fin.last b then excess hz {m} else 0 := by
  change (if i=Fin.last b then (excess hz).map (b+·) else Measure.dirac i.val) {b+m}=_
  split_ifs with e
  · rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    congr 1; ext x; simp
  · have ne : (i:ℕ) ≠ b+m := by have h:=i.isLt; have ne : i.val≠b := fun h => e (Fin.ext h); omega
    simp [Measure.dirac_apply' _ (measurableSet_singleton _),ne]

variable (P : Measure ℕ) [IsProbabilityMeasure P] (root : RenewalRoot.pgf P z=z)
include root hz
private theorem pgf_mass : (∑' a : ℕ,(ENNReal.ofReal z)^a*P {a})=ENNReal.ofReal z := by
  have hi : Integrable (fun a : ℕ => z^a) P := by
    apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz.1.le _)]; exact pow_le_one₀ hz.1.le hz.2.le
  change ∫ n,z^n ∂P=z at root
  conv_rhs => rw [←root,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => pow_nonneg hz.1.le _)),lintegral_countable']
  simp only [ENNReal.ofReal_pow hz.1.le]

private theorem geometric_convolution (m : ℕ) :
    (∑' n : ℕ,(if m≤n then P {n-m} else 0)*excess hz {n})=excess hz {m+1} := by
  let f := fun n : ℕ => (if m≤n then P {n-m} else 0)*excess hz {n}
  have inj : Function.Injective (fun n : ℕ => n+m) := fun _ _ h => Nat.add_right_cancel h
  have sup : Function.support f ⊆ Set.range (fun n : ℕ => n+m) := by
    intro n h
    have ge : m≤n := by by_contra miss; exact h (by simp [f,miss])
    exact ⟨n-m,Nat.sub_add_cancel ge⟩
  change (∑' n,f n)=_; rw [←inj.tsum_eq sup]
  have term (n : ℕ) : f (n+m)=(ENNReal.ofReal (1-z)*(ENNReal.ofReal z)^m)*((ENNReal.ofReal z)^n*P {n}) := by
    simp only [f,Nat.le_add_left,if_true,Nat.add_sub_cancel,excess_mass,pow_add]; ac_rfl
  simp only [term,ENNReal.tsum_mul_left,pgf_mass hz P root,excess_mass,pow_succ,mul_assoc]

theorem high_after (b m : ℕ) (i : Fin (b+1)) :
    ((atArrival (b+1) (Nat.succ_pos _) P) ∘ₖ expand hz b) i {b+(m+1)}=expand hz b i {b+(m+1)} := by
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton _),high_expand]
  by_cases e : i=Fin.last b
  · subst i; rw [if_pos rfl]
    rw [show expand hz b (Fin.last b)=(excess hz).map (b+·) from if_pos rfl]
    rw [lintegral_map Measurable.of_discrete Measurable.of_discrete,lintegral_countable']
    simp only [upper_entry _ _ _ _ _ (by omega : b+1≤b+(m+1))]
    have eq (n : ℕ) : (if b+(m+1)≤b+n+1 then P {b+n+1-(b+(m+1))} else 0)=if m≤n then P {n-m} else 0 := by
      by_cases h : m≤n
      · rw [if_pos h,if_pos (by omega),show b+n+1-(b+(m+1))=n-m by omega]
      · rw [if_neg h,if_neg (by omega)]
    simp only [eq]; exact geometric_convolution hz P root m
  · rw [if_neg e]; have ie : i.val≠b := fun eq => e (Fin.ext eq)
    have ix := i.isLt
    have miss : ¬ b+(m+1) ≤ i.val+1 := by omega
    have expi : expand hz b i=Measure.dirac i.val := if_neg e
    rw [expi,lintegral_dirac' _ Measurable.of_discrete,upper_entry _ _ _ _ _ (by omega),if_neg miss]

end LeanQueueingTheory.Queue.RenewalServers

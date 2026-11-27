import LeanQueueingTheory.Queue.RenewalRoot
import LeanQueueingTheory.Markov.UniformizedKernel
import Mathlib.Probability.Distributions.Bernoulli

/-! # The full GI/M/s chain observed just before consecutive arrivals

Between renewals, an independent clock of rate sμ proposes service
completions. Its acceptance probability is the busy fraction of the servers.
This realizes the pure-death process at all levels, including the last server.
-/
namespace LeanQueueingTheory.Queue.RenewalServers
open MeasureTheory ProbabilityTheory Markov Set Probability.Randomization
open scoped NNReal ENNReal

variable (s : ℕ) (hs : 0<s)

noncomputable def busy (n : ℕ) : unitInterval :=
  ⟨((min n s:ℕ):ℝ)/s,by positivity,(div_le_one (by exact_mod_cast hs)).mpr (by exact_mod_cast min_le_right n s)⟩

noncomputable def proposal : Kernel ℕ ℕ where
  toFun n := bernoulliMeasure (n-1) n (busy s hs n)
  measurable' := Measurable.of_discrete

instance : IsMarkovKernel (proposal s hs) := ⟨fun n => inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure (n-1) n _))⟩

theorem service_rate (μ : ℝ≥0) (n : ℕ) :
    ((s:ℝ)*μ)*(busy s hs n:ℝ)=((min n s:ℕ):ℝ)*μ := by
  change _*(_/_)=_; field_simp [Nat.cast_ne_zero.mpr hs.ne']

private theorem saturated {n : ℕ} (h : s≤n) : (busy s hs n:ℝ)=1 := by
  change ((min n s:ℕ):ℝ)/(s:ℝ)=1
  rw [min_eq_right h,div_self (Nat.cast_ne_zero.mpr hs.ne')]

theorem upper_one (j : ℕ) (hj : s≤j) (x : ℕ) :
    proposal s hs x {j}=if x=j+1 then 1 else 0 := by
  rw [←ofReal_measureReal]
  change ENNReal.ofReal ((bernoulliMeasure _ _ _).real {j})=_
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  simp only [mem_singleton_iff,unitInterval.coe_toNNReal,unitInterval.coe_symm_eq]
  by_cases h : s≤x
  · rw [saturated s hs h]; have hx : 0<x := hs.trans_le h
    have e : x-1=j ↔ x=j+1 := by omega
    split_ifs <;> simp_all
  · have ne : x≠j := by omega
    have miss : x-1≠j := by omega
    have far : x≠j+1 := by omega
    simp [ne,miss,far]

theorem upper_steps (m j : ℕ) (hj : s≤j) (x : ℕ) :
    (proposal s hs^m) x {j}=if x=j+m then 1 else 0 := by
  induction m generalizing j with
  | zero =>
    change Measure.dirac x {j}=_; by_cases h : x=j <;> simp [h]
  | succ m ih =>
    rw [pow_succ']; change (proposal s hs ∘ₘ (proposal s hs^m) x) {j}=_
    rw [Measure.bind_apply (measurableSet_singleton _) (proposal s hs).aemeasurable,lintegral_countable']
    simp only [upper_one s hs j hj,ite_mul,one_mul,zero_mul,tsum_ite_eq,ih _ (by omega : s≤j+1)]
    rw [show j+1+m=j+(m+1) by omega]

theorem drains (x : ℕ) : 0<(proposal s hs^(x+1)) (x+1) {0} := by
  have step (n : ℕ) : 0<proposal s hs (n+1) {n} := by
    refine (ENNReal.toReal_pos_iff.mp ?_).1
    change 0<(bernoulliMeasure _ _ _).real {n}
    rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
    simp [unitInterval.coe_toNNReal,busy]; exact div_pos (lt_min (by positivity) (by exact_mod_cast hs)) (by exact_mod_cast hs)
  have go (n : ℕ) : 0 < (proposal s hs^n) n {0} := by
    induction n with
    | zero => change 0<Measure.dirac 0 {0}; simp
    | succ n ih =>
      rw [pow_succ]; change 0<((proposal s hs^n) ∘ₘ proposal s hs (n+1)) {0}
      rw [Measure.bind_apply (measurableSet_singleton _) (proposal s hs^n).aemeasurable,lintegral_countable']
      exact (ENNReal.mul_pos ih.ne' (step n).ne').trans_le (ENNReal.le_tsum n)
  exact go _

noncomputable def atArrival (counts : Measure ℕ) : Kernel ℕ ℕ where
  toFun i := Uniformization.mix (proposal s hs) counts (i+1)
  measurable' := Measurable.of_discrete

instance (P : Measure ℕ) [IsProbabilityMeasure P] : IsMarkovKernel (atArrival s hs P) :=
  ⟨fun i => inferInstanceAs (IsProbabilityMeasure (Uniformization.mix (proposal s hs) P (i+1)))⟩

theorem upper_entry (P : Measure ℕ) (i j : ℕ) (hj : s≤j) :
    atArrival s hs P i {j}=if j ≤ i+1 then P {i+1-j} else 0 := by
  change Uniformization.mix (proposal s hs) P (i+1) {j}=_; rw [Uniformization.mix_apply _ _ _ (measurableSet_singleton _),lintegral_countable']
  simp only [upper_steps s hs _ _ hj,ite_mul,one_mul,zero_mul]
  by_cases h : j ≤ i+1
  · have e (a : ℕ) : i+1=j+a ↔ a=i+1-j := by omega
    simp [e,h]
  · have e (a : ℕ) : i+1≠j+a := by omega
    simp [e,h]

/-- The low boundary rows integrate the actual pure-death transition
over the next interarrival law, including a gap of length zero. -/
theorem gap_transition (g : ℝ≥0) (A : Measure ℝ≥0) [IsProbabilityMeasure A] (i : ℕ) (D : Set ℕ) :
    atArrival s hs (arrivals g ∘ₘ A) i D=
      ∫⁻ u,Uniformization.transition (proposal s hs) g u (i+1) D ∂A := by
  have md : MeasurableSet D := .of_discrete
  change Uniformization.mix (proposal s hs) (arrivals g ∘ₘ A) (i+1) D=_
  rw [Uniformization.mix_apply _ _ _ md,Measure.lintegral_bind (arrivals g).aemeasurable Measurable.of_discrete.aemeasurable]
  simp only [Uniformization.transition,Uniformization.mix_apply _ _ _ md]; rfl

theorem unique (P : Measure ℕ) [IsProbabilityMeasure P] (positive : ∀ m,0<P {m})
    (p q : Measure ℕ) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (ip : (atArrival s hs P).Invariant p) (iq : (atArrival s hs P).Invariant q) : p=q := by
  have reaches (i : ℕ) : 0<atArrival s hs P i {0} := by
    change 0<Uniformization.mix (proposal s hs) P (i+1) {0}
    rw [Uniformization.mix_apply _ _ _ (measurableSet_singleton _),lintegral_countable']
    exact (ENNReal.mul_pos (drains s hs i).ne' (positive _).ne').trans_le (ENNReal.le_tsum (i+1))
  exact invariant_unique_of_meet _ _ _ ip iq fun i j => ⟨0,.single (reaches i),.single (reaches j)⟩

end LeanQueueingTheory.Queue.RenewalServers

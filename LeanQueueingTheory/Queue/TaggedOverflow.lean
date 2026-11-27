import LeanQueueingTheory.Queue.GIGITail
import LeanQueueingTheory.Probability.IidSequence

/-! # Tagged FCFS completions and exponential envelopes for their tails -/
namespace LeanQueueingTheory.Queue.GIGITail
open MeasureTheory ProbabilityTheory Filter Set Real
open LeanQueueingTheory.Probability.LargeDeviations BackwardWorkload
open scoped Topology ENNReal NNReal
noncomputable section
abbrev History := ℕ → Mark
abbrev histories (V U : Measure ℝ≥0) [IsProbabilityMeasure V] [IsProbabilityMeasure U] :=
  Measure.infinitePi (fun _ : ℕ => V.prod U)
def candidate (n : ℕ) (w : History) := (∑ i ∈ Finset.range n, net (w i)) + service (w n)
def late (x : ℝ) : Set History := {w | ∃ n, x < candidate n w}
@[fun_prop] theorem measurable_candidate (n : ℕ) : Measurable (candidate n) := by unfold candidate; fun_prop
theorem measurable_late : MeasurableSet {p : ℝ × History | p.2 ∈ late p.1} := by
  change MeasurableSet {p : ℝ × History | ∃ n, p.1 < candidate n p.2}
  rw [ofPred_exists]
  exact MeasurableSet.iUnion (fun n => measurableSet_lt measurable_fst ((measurable_candidate n).comp measurable_snd))
theorem late_mono {x y : ℝ} (h : x ≤ y) : late y ⊆ late x :=
  fun _ ⟨n,hn⟩ => ⟨n,h.trans_lt hn⟩

variable {V U : Measure ℝ≥0} [IsProbabilityMeasure V] [IsProbabilityMeasure U]
/-- A genuine positive root has the adjustment coefficient as its value. -/
theorem adjustment_root {μ : Measure ℝ} [IsProbabilityMeasure μ] {θ : ℝ} (hθ : 0 < θ)
    (stable : (∫ u, u ∂μ) < 0) (hi : Integrable (fun u : ℝ => exp (θ*u)) μ) (root : cgf id μ θ = 0) :
    adjustment μ 0 = (θ:EReal) := by
  have weak : cgf id μ θ ≤ θ*0 := by simp [root]
  apply le_antisymm
  · apply max_le (EReal.coe_nonneg.mpr hθ.le) (iSup_le fun t => EReal.coe_le_coe_iff.mpr ?_)
    by_contra! ht
    have h := Cramer.strict_before stable t.property.2.1 t.property.2.2.le hθ ht
    simp [root] at h
  · by_contra! h
    obtain ⟨s,h1,h2⟩ := EReal.exists_between_coe_real h
    have hs := EReal.coe_pos.mp ((le_max_left _ _ : (0:EReal) ≤ adjustment μ 0).trans_lt h1)
    have hst := EReal.coe_lt_coe_iff.mp h2
    exact h1.not_ge (le_adjustment ⟨hs,integrable_exp_mul_of_nonneg_of_le (X := id) hi hs.le hst.le,
      Cramer.strict_before stable hi weak hs hst⟩)

private theorem candidate_bound {t : ℝ} (ht : Feasible (netLaw V U) 0 t) (x : ℝ) (n : ℕ) :
    histories V U {w | x ≤ candidate n w} ≤ ENNReal.ofReal
      (exp (-t*x)*mgf (fun z : ℝ≥0 => (z:ℝ)) V t*(mgf id (netLaw V U) t)^n) := by
  let f := fun (i : ℕ) (z : Mark) => if i=n then service z else net z
  let X := fun i (w : History) => f i (w i)
  have hm (i) : Measurable (f i) := by dsimp [f]; split <;> fun_prop
  have ind : iIndepFun X (histories V U) := iIndepFun_infinitePi hm
  have mX (i) : Measurable (X i) := (hm i).comp (measurable_pi_apply i)
  have hserv := ((feasible_net t).mp ht).2.1
  have intNet : Integrable (fun z => exp (t*net z)) (V.prod U) :=
    (integrable_map_measure (by fun_prop) measurable_net.aemeasurable).mp ht.2.1
  have intF (i) : Integrable (fun z => exp (t*f i z)) (V.prod U) := by
    by_cases h : i=n
    · simpa [f,h] using hserv.comp_fst (ν := U)
    · simpa [f,h] using intNet
  have intX (i) : Integrable (fun w => exp (t*X i w)) (histories V U) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => V.prod U) i).integrable_comp_of_integrable (intF i)
  have one (i) : mgf (X i) (histories V U) t =
      if i=n then mgf (fun z : ℝ≥0 => (z:ℝ)) V t else mgf id (netLaw V U) t := by
    have eq := (measurePreserving_eval_infinitePi (fun _ : ℕ => V.prod U) i).hasLaw.integral_comp (intF i).aestronglyMeasurable
    change mgf (X i) (histories V U) t = mgf (f i) (V.prod U) t at eq
    rw [eq]
    by_cases h : i=n
    · simp only [f,h,if_pos rfl,mgf]
      exact (measurePreserving_fst (μ := V) (ν := U)).hasLaw.integral_comp (f := fun z => exp (t*(z:ℝ))) (by fun_prop)
    · simp only [f,h,if_false,netLaw,mgf_id_map measurable_net.aemeasurable]
  have sum : (∑ i ∈ Finset.range (n+1), X i) = candidate n := by
    ext w; simp only [Finset.sum_apply,Finset.sum_range_succ,X,f,candidate]
    congr 1; apply Finset.sum_congr rfl; intro i hi; simp [(Finset.mem_range.mp hi).ne]
  have mg := ind.mgf_sum (t := t) mX (Finset.range (n+1))
  rw [sum,Finset.prod_range_succ] at mg
  simp_rw [one] at mg
  have prod : (∏ i ∈ Finset.range n, if i=n then mgf (fun z : ℝ≥0 => (z:ℝ)) V t else mgf id (netLaw V U) t) =
      (mgf id (netLaw V U) t)^n := by
    calc
      _ = ∏ _i ∈ Finset.range n, mgf id (netLaw V U) t := Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_range.mp hi).ne
      _ = _ := by simp
  have integ := ind.integrable_exp_mul_sum (s := Finset.range (n+1)) mX (fun i _ => intX i)
  rw [sum] at integ
  rw [←ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  apply (measure_ge_le_exp_mul_mgf x ht.1.le integ).trans_eq
  rw [mg,prod,if_true]; ring

/-- Exponential upper envelope for every positive strictly feasible tilt. -/
theorem late_upper {t : ℝ} (ht : Feasible (netLaw V U) 0 t) :
    ∃ c : ℝ, ∀ x : ℝ, histories V U (late x) ≤ ENNReal.ofReal (exp (c-t*x)) := by
  let r := mgf id (netLaw V U) t
  let m := mgf (fun z : ℝ≥0 => (z:ℝ)) V t
  have hr : r < 1 := by
    change mgf id (netLaw V U) t < 1
    rw [←exp_cgf (X := id) ht.2.1,exp_lt_one_iff]; simpa using ht.2.2
  have pos : 0 < m*(1-r)⁻¹ := mul_pos (mgf_pos ((feasible_net t).mp ht).2.1) (inv_pos.mpr (sub_pos.mpr hr))
  refine ⟨log (m*(1-r)⁻¹),fun x => ?_⟩
  have sub : late x ⊆ ⋃ n, {w | x ≤ candidate n w} := fun w ⟨n,h⟩ => mem_iUnion.mpr ⟨n,h.le⟩
  have sum := (hasSum_geometric_of_lt_one (mgf_nonneg (X := id) (μ := netLaw V U) (t := t)) hr).mul_left (exp (-t*x)*m)
  apply (measure_mono sub).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (candidate_bound ht x)).trans_eq ?_))
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (mul_nonneg (exp_pos _).le mgf_nonneg) (pow_nonneg mgf_nonneg n)) sum.summable,sum.tsum_eq]
  change ENNReal.ofReal (exp (-t*x)*m*(1-r)⁻¹) = _
  rw [show log (m*(1-r)⁻¹)-t*x = log (m*(1-r)⁻¹)+(-t*x) by ring,exp_add,exp_log pos]
  congr 1; ring

/-- A lower envelope for every exponent above the waiting exponent. -/
theorem late_lower {θ t : ℝ} (hθ : 0 ≤ θ) (gt : θ < t) (stable : (∫ z, z ∂netLaw V U) < 0)
    (adj : adjustment (netLaw V U) 0 = (θ:EReal)) :
    ∃ c : ℝ, ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (exp (c-t*x)) ≤ histories V U (late x) := by
  let X := fun i (w : History) => net (w i)
  have law (i) : HasLaw (X i) (netLaw V U) (histories V U) := by
    exact ⟨(measurable_net.comp (measurable_pi_apply i)).aemeasurable,(Measure.map_map measurable_net (measurable_pi_apply i)).symm.trans
      (congrArg (Measure.map net) (Measure.infinitePi_map_eval (fun _ : ℕ => V.prod U) i))⟩
  have ii : iIndepFun X (histories V U) := iIndepFun_infinitePi (fun _ => measurable_net)
  have lim := iid_exponent law (fun _ => measurable_net.comp (measurable_pi_apply _)) ii stable
  rw [adj,←EReal.coe_neg] at lim
  obtain ⟨K,hK⟩ := (lim.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.mpr (neg_lt_neg gt)))).exists_forall_of_atTop
  let H := max 1 K
  have hp : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have bd (q : ℝ) (hq : H ≤ q) : ENNReal.ofReal (exp (q*(-t))) ≤ overflowProb (histories V U) (offered X) 0 q :=
    exp_le_of_le_logScale (hp.trans_le hq) (hK _ ((le_max_right _ _).trans hq)).le
  refine ⟨-t*(H+1),fun x hx => ?_⟩
  let q := max H (x+1)
  apply le_trans _ ((bd q (le_max_left _ _)).trans (measure_mono ?_))
  · apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have tpos := hθ.trans_lt gt
    have qle : q ≤ H+1+x := max_le (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left qle tpos.le]
  · intro w hw
    obtain ⟨n,hn⟩ := mem_iUnion.mp hw
    refine ⟨n,?_⟩
    change q ≤ offered X n w - (n:ℝ)*0 at hn
    simp only [offered,Finset.sum_apply,X,mul_zero,sub_zero] at hn
    change x < (∑ i ∈ Finset.range n, net (w i))+service (w n)
    linarith [le_max_right H (x+1), (w n).1.coe_nonneg]

end
end LeanQueueingTheory.Queue.GIGITail

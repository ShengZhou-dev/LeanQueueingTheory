import LeanQueueingTheory.Markov.BatchMarkovTransform
import LeanQueueingTheory.Markov.StationaryProposals

/-! # Stationary customer and batch intensities from the same marked BMAP path -/
namespace LeanQueueingTheory.Markov.BatchMarkov
open MeasureTheory ProbabilityTheory Matrix Set MarkedChain
open LeanQueueingTheory.Probability IidSequence
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  (B : BatchMarkov I)
abbrev Draw (I : Type*) := I → I × ℕ
noncomputable abbrev drawLaw := Measure.pi (fun i => (B.mark i).toMeasure)
noncomputable abbrev draws := Measure.infinitePi (fun _ : ℕ => B.drawLaw)

def phaseStep (i : I) (m : Draw I) := (m i).1
noncomputable def phaseKernel : Kernel I I where
  toFun i := ((B.mark i).map Prod.fst).toMeasure
  measurable' := Measurable.of_discrete
instance : IsMarkovKernel B.phaseKernel := ⟨fun i => inferInstanceAs (IsProbabilityMeasure ((B.mark i).map Prod.fst).toMeasure)⟩

theorem phase_row (i : I) : HasLaw (phaseStep i) (B.phaseKernel i) B.drawLaw :=
  (show HasLaw Prod.fst (B.phaseKernel i) (B.mark i).toMeasure from
    ⟨measurable_fst.aemeasurable,PMF.toMeasure_map _ _ measurable_fst⟩).comp (measurePreserving_eval (fun u => (B.mark u).toMeasure) i).hasLaw

theorem phase_mass (i j : I) : (B.phaseKernel i).real {j} = B.stepMatrix 1 i j := by
  change (((B.mark i).map Prod.fst).toMeasure).real _=_
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.map_apply,ENNReal.tsum_prod',tsum_fintype]
  rw [Finset.sum_eq_single j]
  · simp [stepMatrix,gain]
  · intro k _ ne; simp [Ne.symm ne]
  · simp

theorem stationary_phase (π : Measure I) [IsProbabilityMeasure π]
    (balance : (fun i => π.real {i}) ᵥ* B.symbol 1 = 0) : B.phaseKernel.Invariant π := by
  rw [B.symbol_eq 1 le_rfl,vecMul_smul,vecMul_sub,vecMul_one] at balance
  have eq : (fun i => π.real {i}) ᵥ* B.stepMatrix 1 = fun i => π.real {i} := by
    apply sub_eq_zero.mp
    exact (smul_eq_zero.mp balance).resolve_left (NNReal.coe_ne_zero.mpr B.speed_pos.ne')
  rw [FiniteInvariant.balance_iff]; intro j
  simpa only [B.phase_mass,vecMul,dotProduct] using congrFun eq j

def issued (n : ℕ) (z : I × (ℕ → Draw I)) := (z.2 n (after phaseStep n z.1 z.2)).2
def reward (a : ℕ → ℕ) (n : ℕ) (z : I × (ℕ → Draw I)) := ∑ k ∈ Finset.range n, a (issued k z)

omit [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem recorded_count (n : ℕ) (i : I) (w : ℕ → Draw I) :
    after (fun x m => advance x (m x.2)) n (0,i) w =
      (reward id n (i,w),after phaseStep n i w) := by
  induction n with
  | zero => simp [after,reward]
  | succ n ih => rw [after_succ_last,ih,after_succ_last]; simp [reward,Finset.sum_range_succ,advance,issued,phaseStep]

omit [DecidableEq I] in
theorem measurable_issued (n : ℕ) : Measurable (issued (I := I) n) := by
  have hm : Measurable (fun z : I × (ℕ → Draw I) => after phaseStep n z.1 z.2) :=
    measurable_from_prod_countable_right (measurable_after_of_countable_states phaseStep
    (fun i => measurable_fst.comp (measurable_pi_apply i)) n)
  have ev : Measurable (fun z : I × Draw I => (z.2 z.1).2) :=
    measurable_from_prod_countable_right (fun i => measurable_snd.comp (measurable_pi_apply i))
  exact ev.comp (hm.prodMk ((measurable_pi_apply n).comp measurable_snd))

theorem common_row (x : State I) : HasLaw (fun m : Draw I => advance x (m x.2)) (B.kernel x) B.drawLaw :=
  (show HasLaw (advance x) (B.kernel x) (B.mark x.2).toMeasure from
    ⟨Measurable.of_discrete.aemeasurable,PMF.toMeasure_map _ _ Measurable.of_discrete⟩).comp (measurePreserving_eval (fun u => (B.mark u).toMeasure) x.2).hasLaw

theorem joint_counts (n : ℕ) (i : I) : HasLaw (fun w => (reward id n (i,w),after phaseStep n i w))
    ((B.kernel^n) (0,i)) B.draws := by
  have h := kernel_law (fun (x : State I) (m : Draw I) => advance x (m x.2))
    (fun _ => Measurable.of_discrete) B.drawLaw B.kernel B.common_row n (0,i)
  exact h.congr (ae_of_all _ fun w => (recorded_count n i w).symm)

variable (π : Measure I) [IsProbabilityMeasure π]

noncomputable def rewardRate (a : ℕ → ℕ) : ℝ≥0∞ :=
  ∑ i, π {i} * ∑ j, ∑' k, (a (k+1):ℝ≥0∞)*ENNReal.ofReal (B.batch k i j)

private theorem split_nat (f : ℕ → ℝ≥0∞) : (∑' n, f n)=f 0+∑' n, f (n+1) := by
  exact tsum_eq_zero_add' (f := f) ENNReal.summable

private theorem scale_back (s : ℝ≥0) (h : 0<s) (u : ℝ≥0∞) (v : ℝ) :
    u * ENNReal.ofReal ((s:ℝ)⁻¹*v) * s = u * ENNReal.ofReal v := by
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr s.coe_nonneg),ENNReal.ofReal_inv_of_pos (show (0:ℝ)<s from h),ENNReal.ofReal_coe_nnreal]
  calc
    _ = (u*ENNReal.ofReal v)*((s:ℝ≥0∞)⁻¹*s) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr h.ne') ENNReal.coe_ne_top,mul_one]

set_option maxHeartbeats 500000 in
theorem reward_tick (a : ℕ → ℕ) (h0 : a 0=0) (inv : B.phaseKernel.Invariant π) (n : ℕ) :
    (∫⁻ z, (a (issued n z):ℝ≥0∞) ∂π.prod B.draws) * B.speed = B.rewardRate π a := by
  let : Nonempty (Draw I) := ⟨fun i => (i,0)⟩
  let f := fun z : I × (ℕ → Draw I) => (a ((z.2 0 z.1).2):ℝ≥0∞)
  have hm : Measurable f := measurable_from_prod_countable_right fun i =>
    (Measurable.of_discrete (f := fun v : I×ℕ => (a v.2:ℝ≥0∞))).comp ((measurable_pi_apply i).comp (measurable_pi_apply 0))
  have h := (stationary_tail phaseStep (fun i => measurable_fst.comp (measurable_pi_apply i)) B.drawLaw
    B.phaseKernel B.phase_row π inv n).lintegral_comp hm.aemeasurable
  change (∫⁻ z, (a ((suffix n z.2 0 (after phaseStep n z.1 z.2)).2):ℝ≥0∞) ∂π.prod B.draws) = _ at h
  simp only [suffix,Nat.add_zero] at h
  change (∫⁻ z, (a (issued n z):ℝ≥0∞) ∂π.prod B.draws) = _ at h
  rw [h,lintegral_prod _ hm.aemeasurable,lintegral_fintype,Finset.sum_mul]
  have inner (i : I) : (∫⁻ w, f (i,w) ∂B.draws) = ∑ j, ∑' k, (a k:ℝ≥0∞)*B.mark i (j,k) := by
    have mp := (measurePreserving_eval (fun u => (B.mark u).toMeasure) i).comp (measurePreserving_eval_infinitePi (fun _ : ℕ => B.drawLaw) 0)
    have eq := mp.hasLaw.lintegral_comp (f := fun v : I × ℕ => (a v.2:ℝ≥0∞)) Measurable.of_discrete.aemeasurable
    change (∫⁻ w, f (i,w) ∂B.draws) = _ at eq
    rw [eq,lintegral_countable',ENNReal.tsum_prod',tsum_fintype]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have term (i j : I) : (∑' k, (a k:ℝ≥0∞)*B.mark i (j,k)) * B.speed =
      ∑' k, (a (k+1):ℝ≥0∞)*ENNReal.ofReal (B.batch k i j) := by
    rw [split_nat (fun k => (a k:ℝ≥0∞)*B.mark i (j,k)),h0,Nat.cast_zero,zero_mul,zero_add,←ENNReal.tsum_mul_right]
    apply tsum_congr; intro k
    exact scale_back B.speed B.speed_pos _ _
  simp_rw [inner,mul_right_comm _ (π {_}) (B.speed:ℝ≥0∞),Finset.sum_mul,term]
  simp only [rewardRate,Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm ..

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The assertion is an extended expectation and includes infinite mean batch size. -/
theorem reward_time (a : ℕ → ℕ) (h0 : a 0=0) (inv : B.phaseKernel.Invariant π)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} (hN : ContinuousTime.IsPoissonProcess N B.speed P) (t : ℝ≥0) :
    (∫⁻ z : Ω × (I × (ℕ → Draw I)), (reward a (N t z.1) z.2:ℝ≥0∞) ∂P.prod (π.prod B.draws)) = (t:ℝ≥0∞)*B.rewardRate π a := by
  let inc := fun (k : ℕ) (z : I × (ℕ → Draw I)) => (a (issued k z):ℝ≥0∞)
  have hm (k) : Measurable (inc k) := (Measurable.of_discrete (f := fun b : ℕ => (a b:ℝ≥0∞))).comp (measurable_issued k)
  have hr (k : ℕ) : Measurable (fun z : I × (ℕ → Draw I) => (reward a k z:ℝ≥0∞)) := by
    simp only [reward,Nat.cast_sum]; exact Finset.measurable_sum _ (fun j _ => hm j)
  have ht : Measurable (fun z : Ω × (I × (ℕ → Draw I)) => (reward a (N t z.1) z.2:ℝ≥0∞)) :=
    (show Measurable (fun z : ℕ × (I × (ℕ → Draw I)) => (reward a z.1 z.2:ℝ≥0∞)) from measurable_from_prod_countable_right hr).comp (((hN.measurable t).comp measurable_fst).prodMk measurable_snd)
  have tick (k : ℕ) : (∫⁻ z, inc k z ∂π.prod B.draws) = B.rewardRate π a / B.speed :=
    (ENNReal.eq_div_iff (ENNReal.coe_ne_zero.mpr B.speed_pos.ne') ENNReal.coe_ne_top).mpr (by rw [mul_comm]; exact B.reward_tick π a h0 inv k)
  have total (k) : (∫⁻ z, (reward a k z:ℝ≥0∞) ∂π.prod B.draws) = (k:ℝ≥0∞)*(B.rewardRate π a / B.speed) := by
    change (∫⁻ z, ((∑ j ∈ Finset.range k, a (issued j z)):ℕ) ∂π.prod B.draws) = _
    simp only [Nat.cast_sum]
    rw [lintegral_finsetSum _ (fun j _ => hm j)]
    change (∑ j ∈ Finset.range k, ∫⁻ z, inc j z ∂π.prod B.draws) = _
    simp only [tick,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [lintegral_prod _ ht.aemeasurable]
  simp_rw [total]
  have meas : Measurable (fun x : Ω => (N t x:ℝ≥0∞)) := (Measurable.of_discrete (f := fun k : ℕ => (k:ℝ≥0∞))).comp (hN.measurable t)
  rw [lintegral_mul_const _ meas]
  have mean : (∫⁻ w, (N t w:ℝ≥0∞) ∂P) = (B.speed:ℝ≥0∞)*t := by
    rw [(hN.count_law t).lintegral_comp (f := fun n : ℕ => (n:ℝ≥0∞)) Measurable.of_discrete.aemeasurable]
    have e := ofReal_integral_eq_lintegral_ofReal (Poisson.integrable_count (B.speed*t)) (ae_of_all _ fun n => Nat.cast_nonneg n)
    rw [Poisson.mean] at e
    simpa [Poisson.countLaw] using e.symm
  rw [mean,div_eq_mul_inv]
  calc
    _ = (t:ℝ≥0∞)*B.rewardRate π a*((B.speed:ℝ≥0∞)*(B.speed:ℝ≥0∞)⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr B.speed_pos.ne') ENNReal.coe_ne_top,mul_one]

end LeanQueueingTheory.Markov.BatchMarkov

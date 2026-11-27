import LeanQueueingTheory.ContinuousTime.InterruptedPoisson
import LeanQueueingTheory.ContinuousTime.PoissonFromGaps
import LeanQueueingTheory.Markov.MarkedChain
import LeanQueueingTheory.Probability.MixedPoisson
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # The ON/OFF Poisson first-arrival clock

At a proposal of the common clock a fresh independent mark proposes an
arrival, a switch to OFF, or a switch to ON. Incompatible proposals leave the
state unchanged. Before the first accepted arrival the three states are
absorbed, ON, and OFF, respectively.
-/
namespace LeanQueueingTheory.ContinuousTime.InterruptedPoisson
open MeasureTheory ProbabilityTheory Set Filter
open LeanQueueingTheory.Probability LeanQueueingTheory.Markov
open scoped ENNReal NNReal Topology
namespace Rates
variable (r : Rates)

theorem total_pos : 0 < r.total := by unfold total; linarith [r.arrival_pos,r.off_pos,r.on_pos]

private def markRate (j : Fin 3) := if j = 0 then r.arrival else if j = 1 then r.off else r.onRate
private theorem markRate_pos (j : Fin 3) : 0 < r.markRate j := by
  fin_cases j <;> simp [markRate,r.arrival_pos,r.off_pos,r.on_pos]

noncomputable def markPMF : PMF (Fin 3) := PMF.ofFintype
  (fun j => ENNReal.ofReal (r.markRate j / r.total)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (r.markRate_pos j).le r.total_pos.le),
      ← Finset.sum_div, Fin.sum_univ_three]
    simp [markRate]
    exact div_self r.total_pos.ne')

noncomputable abbrev marks := Measure.infinitePi (fun _ : ℕ => r.markPMF.toMeasure)

private theorem mark_probability (j : Fin 3) : r.markPMF.toMeasure.real {j} = r.markRate j / r.total := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ j (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (div_nonneg (r.markRate_pos j).le r.total_pos.le)

/-- Mark 0 proposes an arrival, 1 proposes OFF and 2 proposes ON.
Only an arrival proposal in ON ends the first interarrival interval. -/
def phaseStep (i m : Fin 3) : Fin 3 :=
  if i = 0 then 0 else if m = 0 then (if i = 1 then 0 else i) else if m = 1 then 2 else 1

noncomputable def survivalSteps (n : ℕ) (i : Fin 3) : ℝ :=
  r.marks.real (MarkedChain.after phaseStep n i ⁻¹' ({0}ᶜ : Set (Fin 3)))

private theorem absorbed (n : ℕ) : r.survivalSteps n 0 = 0 := by
  have he : MarkedChain.after phaseStep n 0 ⁻¹' ({0}ᶜ : Set (Fin 3)) = ∅ := by
    ext w
    simp [MarkedChain.after_absorbing phaseStep (i := 0) (by simp [phaseStep])]
  simp [survivalSteps, he]

private theorem initial (i : Fin 3) (hi : i ≠ 0) : r.survivalSteps 0 i = 1 := by
  simp [survivalSteps,MarkedChain.after,hi]

private theorem recursion (n : ℕ) :
    r.survivalSteps (n+1) 1 = (r.onRate*r.survivalSteps n 1 + r.off*r.survivalSteps n 2)/r.total ∧
    r.survivalSteps (n+1) 2 = (r.onRate*r.survivalSteps n 1 + (r.arrival+r.off)*r.survivalSteps n 2)/r.total := by
  have hb (i : Fin 3) := MarkedChain.backward r.markPMF.toMeasure phaseStep i n (B := ({0}ᶜ : Set (Fin 3))) (.of_discrete)
  change ∀ i, r.survivalSteps (n+1) i = ∑ j, r.markPMF.toMeasure.real {j} * r.survivalSteps n (phaseStep i j) at hb
  simp_rw [r.mark_probability, Fin.sum_univ_three] at hb
  constructor
  · rw [hb]
    simp [phaseStep,markRate,r.absorbed]
    ring
  · rw [hb]
    simp [phaseStep,markRate]
    ring

/-- Exact no-arrival probability after a fixed number of marked clock ticks. -/
theorem survival_steps (n : ℕ) : r.survivalSteps n 1 =
    r.weight*(1-r.fast/r.total)^n + (1-r.weight)*(1-r.slow/r.total)^n := by
  let f := 1-r.fast/r.total
  let l := 1-r.slow/r.total
  have ht := r.total_pos.ne'
  have sum : f+l = 1 := by
    dsimp [f,l]
    field_simp
    linarith [r.sum_roots]
  have prod : f*l = r.arrival*r.onRate/r.total^2 := by
    dsimp [f,l]
    field_simp
    linear_combination r.prod_roots - r.total*r.sum_roots
  have hrec (j : ℕ) : r.survivalSteps (j+2) 1 = r.survivalSteps (j+1) 1 - f*l*r.survivalSteps j 1 := by
    rw [prod, (r.recursion (j+1)).1, (r.recursion j).1, (r.recursion j).2]
    field_simp
    unfold total
    ring
  change r.survivalSteps n 1 = r.weight*f^n + (1-r.weight)*l^n
  induction n using Nat.twoStepInduction with
  | zero => simp [r.initial 1 (by decide)]
  | one =>
    rw [(r.recursion 0).1, r.initial 1 (by decide), r.initial 2 (by decide)]
    simp only [pow_one, mul_one]
    dsimp [f,l]
    field_simp
    have h := r.recover_rates.1
    unfold total
    linarith
  | more j h₀ h₁ =>
    rw [hrec j,h₁,h₀]
    simp only [pow_succ]
    linear_combination -(r.weight*f^j*f + (1-r.weight)*l^j*l) * sum

private theorem factor_bounds {v : ℝ} (hv : v = r.fast ∨ v = r.slow) :
    0 ≤ 1-v/r.total ∧ 1-v/r.total < 1 := by
  have hs := r.sum_roots
  have hp := r.slow_pos
  have ho := r.ordered
  have hvp : 0 < v := hv.elim (fun h => h ▸ hp.trans ho) (fun h => h ▸ hp)
  have hvt : v ≤ r.total := by rcases hv with rfl | rfl <;> linarith
  exact ⟨sub_nonneg.mpr ((div_le_one r.total_pos).mpr hvt), sub_lt_self _ (div_pos hvp r.total_pos)⟩

private theorem survives_vanishes : Tendsto (fun n => r.survivalSteps n 1) atTop (𝓝 0) := by
  have hf := r.factor_bounds (v := r.fast) (Or.inl rfl)
  have hl := r.factor_bounds (v := r.slow) (Or.inr rfl)
  simp_rw [r.survival_steps]
  simpa only [mul_zero, add_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hf.1 hf.2).const_mul r.weight).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hl.1 hl.2).const_mul (1-r.weight))

private def Hit (w : ℕ → Fin 3) (n : ℕ) := MarkedChain.after phaseStep (n+1) 1 w = 0

private theorem hit_measurable (n : ℕ) : MeasurableSet {w | Hit w n} :=
  measurableSet_eq_fun (MarkedChain.measurable_after phaseStep _ _) measurable_const

private theorem hit_eventually : ∀ᵐ w ∂r.marks, ∃ n, Hit w n := by
  rw [ae_iff, ← measureReal_eq_zero_iff (measure_ne_top _ _)]
  apply le_antisymm _ measureReal_nonneg
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds r.survives_vanishes
  intro n
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro w hw
  change MarkedChain.after phaseStep n 1 w ≠ 0
  cases n with
  | zero => change (1 : Fin 3) ≠ 0; decide
  | succ n => exact fun h => hw ⟨n,h⟩

private theorem hit_or_never (w : ℕ → Fin 3) : ∃ n, Hit w n ∨ ¬∃ k, Hit w k := by
  by_cases h : ∃ k, Hit w k
  · obtain ⟨n,hn⟩ := h
    exact ⟨n,Or.inl hn⟩
  · exact ⟨0,Or.inr h⟩

/-- Index of the first proposal accepted as an arrival (zero-based).
The fallback value on the null event of no accepted proposal is zero. -/
noncomputable def firstHit (w : ℕ → Fin 3) : ℕ := by classical exact Nat.find (hit_or_never w)

theorem measurable_firstHit : Measurable firstHit := by
  classical
  apply measurable_find hit_or_never
  intro n
  have hm : MeasurableSet {w | ∃ k, Hit w k} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion hit_measurable
  exact (hit_measurable n).union hm.compl

private theorem survives_iff (w : ℕ → Fin 3) (h : ∃ n, Hit w n) (n : ℕ) :
    MarkedChain.after phaseStep n 1 w ≠ 0 ↔ n ≤ firstHit w := by
  classical
  have hk : Hit w (firstHit w) := (Nat.find_spec (hit_or_never w)).resolve_right (not_not.mpr h)
  have persists {j k : ℕ} (hj : MarkedChain.after phaseStep j 1 w = 0) (hjk : j ≤ k) :
      MarkedChain.after phaseStep k 1 w = 0 := by
    induction k, hjk using Nat.le_induction with
    | base => exact hj
    | succ k _ ih => rw [MarkedChain.after_succ_last,ih]; simp [phaseStep]
  constructor
  · intro hs
    by_contra! hn
    exact hs (persists hk hn)
  · intro hn
    cases n with
    | zero => change (1 : Fin 3) ≠ 0; decide
    | succ j =>
      intro hj
      have hmin : firstHit w ≤ j := Nat.find_min' (hit_or_never w) (Or.inl hj)
      omega

/-- At a fixed index the first-hit event depends almost surely only on
the marks through that index. The fallback on the null event of never hitting
does not enter the independence calculation. -/
theorem firstHit_indep_suffix (n : ℕ) (B : Set (ℕ → Fin 3)) (hB : MeasurableSet B) :
    r.marks (firstHit ⁻¹' {n} ∩ IidSequence.suffix (n+1) ⁻¹' B) =
      r.marks (firstHit ⁻¹' {n}) * r.marks B := by
  let pre := fun w : ℕ → Fin 3 => fun i : Fin (n+1) => w i
  let extend := fun v : Fin (n+1) → Fin 3 => fun j : ℕ => if h : j < n+1 then v ⟨j,h⟩ else 0
  let A := {v | MarkedChain.after phaseStep n 1 (extend v) ≠ 0 ∧
    MarkedChain.after phaseStep (n+1) 1 (extend v) = 0}
  have eq : firstHit ⁻¹' {n} =ᵐ[r.marks] pre ⁻¹' A := by
    filter_upwards [r.hit_eventually] with w hw
    have agree (j : ℕ) (hj : j ≤ n+1) : MarkedChain.after phaseStep j 1 (extend (pre w)) =
        MarkedChain.after phaseStep j 1 w := MarkedChain.after_congr _ _ _ (fun k hk => by simp only [extend, pre, dif_pos (hk.trans_le hj)])
    change (firstHit w = n) = (_ ≠ 0 ∧ _ = 0)
    rw [agree n (Nat.le_succ n),agree (n+1) le_rfl]
    have h0 := survives_iff w hw n
    have h1 := survives_iff w hw (n+1)
    apply propext
    by_cases hn : MarkedChain.after phaseStep n 1 w = 0 <;>
      by_cases hs : MarkedChain.after phaseStep (n+1) 1 w = 0 <;> simp_all <;> omega
  have eq' := measure_congr (eq.inter (Filter.EventuallyEq.rfl (f := IidSequence.suffix (n+1) ⁻¹' B)))
  rw [eq', measure_congr eq, (IidSequence.prefix_indep_suffix r.markPMF.toMeasure (n+1)).measure_inter_preimage_eq_mul A B .of_discrete hB]
  congr 1
  exact (IidSequence.suffix_law r.markPMF.toMeasure (n+1)).measure_eq hB

/-- Clock time of the first accepted arrival proposal. -/
noncomputable def firstArrival {Ω : Type*} (e : Ω → Epochs) (p : Ω × (ℕ → Fin 3)) :=
  (e p.1).time (firstHit p.2)

theorem measurable_firstArrival {Ω : Type*} [MeasurableSpace Ω] (e : Ω → Epochs)
    (hm : ∀ n, Measurable (fun ω => (e ω).time n)) : Measurable (firstArrival e) := by
  have h : Measurable (fun z : Ω × ℕ => (e z.1).time z.2) := measurable_from_prod_countable_left hm
  exact h.comp (measurable_fst.prodMk (measurable_firstHit.comp measurable_snd))

/-- The clock is independent of its proposal marks. The probability of
survival at an arbitrary clock count is the Poisson mixture of the actual
discrete first-passage probabilities. -/
private theorem survival_clock {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → Epochs) (hm : ∀ j, Measurable (fun w => (e w).time j)) (t : ℝ) {θ : ℝ≥0}
    (hl : HasLaw (fun w => (e w).count t) (poissonMeasure θ) P) :
    (P.prod r.marks).real {p | t < firstArrival e p} = ∫ n, r.survivalSteps n 1 ∂poissonMeasure θ := by
  let N := fun w => (e w).count t
  have hN : Measurable N := Epochs.measurable_count hm measurable_const
  let B := fun n => MarkedChain.after phaseStep n 1 ⁻¹' ({0}ᶜ : Set (Fin 3))
  have hB (n) : MeasurableSet (B n) := (MarkedChain.measurable_after phaseStep _ _) (.of_discrete)
  let E : Set (Ω × (ℕ → Fin 3)) := {p | p.2 ∈ B (N p.1)}
  have hE : MeasurableSet E := by
    have h : MeasurableSet {q : ℕ × (ℕ → Fin 3) | q.2 ∈ B q.1} :=
      ((measurable_from_prod_countable_right (fun n => MarkedChain.measurable_after phaseStep n 1)) (.of_discrete : MeasurableSet ({0}ᶜ : Set (Fin 3))))
    exact (hN.comp measurable_fst |>.prodMk measurable_snd) h
  have eq : {p | t < firstArrival e p} =ᵐ[P.prod r.marks] E := by
    filter_upwards [(measurePreserving_snd (μ := P) (ν := r.marks)).quasiMeasurePreserving.tendsto_ae.eventually r.hit_eventually] with p hp
    change (t < (e p.1).time (firstHit p.2)) = (MarkedChain.after phaseStep (N p.1) 1 p.2 ≠ 0)
    apply propext
    exact ((e p.1).count_le _ _).symm.trans (survives_iff p.2 hp _).symm
  rw [measureReal_congr eq, measureReal_def, Measure.prod_apply hE,
    ← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable (Eventually.of_forall (fun _ => measure_lt_top _ _))]
  exact hl.integral_comp (f := fun n => r.survivalSteps n 1) Measurable.of_discrete.aestronglyMeasurable

private theorem poissonized_survival (t : ℝ≥0) :
    let c : ℝ≥0 := ⟨r.total,r.total_pos.le⟩
    (∫ n, r.survivalSteps n 1 ∂poissonMeasure (c*t)) = (Hyperexponential.law r.mixture).real (Ioi (t : ℝ)) := by
  intro c
  have integ (v : ℝ) (hv : v = r.fast ∨ v = r.slow) :
      Integrable (fun n : ℕ => (1-v/r.total)^n) (poissonMeasure (c*t)) := by
    have hb := r.factor_bounds hv
    exact (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall (fun n => by rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hb.1 n)]; exact pow_le_one₀ hb.1 hb.2.le))
  simp_rw [r.survival_steps]
  rw [integral_add ((integ _ (Or.inl rfl)).const_mul _) ((integ _ (Or.inr rfl)).const_mul _),
    integral_const_mul, integral_const_mul, Randomization.poisson_pgf, Randomization.poisson_pgf,
    Hyperexponential.survival _ t.coe_nonneg, Fintype.sum_bool]
  change r.weight * Real.exp ((r.total*t)*(1-r.fast/r.total-1)) +
    (1-r.weight)*Real.exp ((r.total*t)*(1-r.slow/r.total-1)) = _ + _
  have tidy (v : ℝ) : (r.total*t)*(1-v/r.total-1) = -(v*t) := by
    field_simp [r.total_pos.ne']
    ring
  simp only [tidy,mixture,Bool.false_eq_true,↓reduceIte]
  rfl

/-- Theorem 2.3 for a marked-clock realization. The first accepted epoch has
the hyperexponential distribution with the textbook rates and mixture weight.
The clock count and marks specify the process, without assuming forward
equations or a law for the first accepted time. -/
theorem first_arrival_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → Epochs) (hm : ∀ j, Measurable (fun w => (e w).time j))
    (hfirst : ∀ w, 0 < (e w).time 0)
    (hN : IsPoissonProcess (fun t w => (e w).count t) ⟨r.total,r.total_pos.le⟩ P) :
    HasLaw (firstArrival e) (Hyperexponential.law r.mixture) (P.prod r.marks) := by
  have hτ := measurable_firstArrival e hm
  refine ⟨hτ.aemeasurable, Measure.ext_of_Iic _ _ (fun x => ?_)⟩
  have hneg (p : Ω × (ℕ → Fin 3)) : 0 < firstArrival e p :=
    (hfirst p.1).trans_le ((e p.1).ordered.monotone (Nat.zero_le _))
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := Hyperexponential.law r.mixture),
    map_measureReal_apply hτ measurableSet_Iic]
  congr 1
  by_cases hx : 0 ≤ x
  · let t : ℝ≥0 := ⟨x,hx⟩
    have h := r.survival_clock P e hm x (hN.count_law t)
    rw [r.poissonized_survival t] at h
    have hleft := probReal_compl_eq_one_sub (μ := P.prod r.marks) (hτ (measurableSet_Iic (a := x)))
    have hright := probReal_compl_eq_one_sub (μ := Hyperexponential.law r.mixture) (measurableSet_Iic (a := x))
    rw [← preimage_compl, compl_Iic] at hleft
    rw [compl_Iic] at hright
    change (P.prod r.marks).real (firstArrival e ⁻¹' Ioi x) = (Hyperexponential.law r.mixture).real (Ioi x) at h
    linarith
  · have he : firstArrival e ⁻¹' Iic x = ∅ := by
      ext p
      change firstArrival e p ≤ x ↔ False
      exact iff_false_intro (by linarith [hneg p])
    rw [he, measureReal_empty, ← cdf_eq_real, Hyperexponential.cdf_eq]
    simp [hx]

end Rates
end LeanQueueingTheory.ContinuousTime.InterruptedPoisson

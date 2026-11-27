import LeanQueueingTheory.Markov.UniformizedGrid
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The generator of a uniformized chain

At a short horizon the zero-tick and one-tick events determine the first
derivative. Bounding the same nonnegative series for a set and its complement
controls every higher-order term, even on a countably infinite state space.
-/
namespace LeanQueueingTheory.Markov.Uniformization
open MeasureTheory ProbabilityTheory Set Filter
open LeanQueueingTheory.Probability
open scoped ENNReal NNReal Topology
variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]

private theorem first_two (K : Kernel E E) [IsMarkovKernel K] (c t : ℝ≥0) (i : E)
    (A : Set E) :
    Real.exp (-(c*t : ℝ)) * ((Measure.dirac i).real A + (c*t : ℝ)*(K i).real A) ≤
      (transition K c t i).real A := by
  let ν := Poisson.countLaw c t
  have hA : MeasurableSet A := .of_discrete
  have prob : IsProbabilityMeasure (transition K c t i) := inferInstanceAs (IsProbabilityMeasure (mix K ν i))
  let f := fun n : ℕ => ν {n} * (K^n) i A
  have hle : f 0 + f 1 ≤ transition K c t i A := by
    change _ ≤ (Measure.sum (fun n => ν {n} • (K^n) i)) A
    rw [Measure.sum_apply _ hA]
    change f 0 + f 1 ≤ ∑' n, f n
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero,zero_add] using
      (ENNReal.sum_le_tsum (f := f) (Finset.range 2))
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hle
  have hfin (n : ℕ) : f n ≠ ⊤ := by
    have inst := pow_markov K n
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  rw [ENNReal.toReal_add (hfin 0) (hfin 1)] at hreal
  change (ν {0} * (K^0) i A).toReal + (ν {1} * (K^1) i A).toReal ≤ _ at hreal
  simp only [ENNReal.toReal_mul, pow_one, pow_zero] at hreal
  change ν.real {0} * (Measure.dirac i).real A + ν.real {1} * (K i).real A ≤ _ at hreal
  simp only [ν,Poisson.countLaw_singleton,pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,div_one,mul_one] at hreal
  rw [mul_add, ← mul_assoc _ ((c : ℝ)*t)]
  exact hreal

private noncomputable def lower (c a b t : ℝ) := Real.exp (-(c*t)) * (a + c*t*b)

private theorem lower_deriv (c a b : ℝ) : HasDerivAt (lower c a b) (c*(b-a)) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).const_mul c
  have hd := h.neg.exp.mul ((h.mul_const b).const_add a)
  convert! hd using 1
  simp
  ring

/-- The infinitesimal rate for membership in any measurable set, including
off-diagonal singleton jump rates and diagonal holding rates. -/
theorem generator (K : Kernel E E) [IsMarkovKernel K] (c : ℝ≥0) (i : E) (A : Set E) :
    HasDerivWithinAt (fun t : ℝ => (transition K c t.toNNReal i).real A)
      ((c : ℝ)*((K i).real A - (Measure.dirac i).real A)) (Ici 0) 0 := by
  let a := (Measure.dirac i).real A
  let b := (K i).real A
  let F := fun t : ℝ => (transition K c t.toNNReal i).real A
  let L := lower c a b
  let U := fun t => 1-lower c (1-a) (1-b) t
  have hL : HasDerivAt L ((c : ℝ)*(b-a)) 0 := lower_deriv _ _ _
  have hU : HasDerivAt U ((c : ℝ)*(b-a)) 0 := by
    have hh : HasDerivAt U (-((c : ℝ)*((1-b)-(1-a)))) 0 := (lower_deriv (c : ℝ) (1-a) (1-b)).const_sub 1
    convert hh using 1
    ring
  have h0 : F 0 = a := by simp [F,a,transition_zero,Kernel.id_apply]
  have L0 : L 0 = a := by simp [L,lower]
  have U0 : U 0 = a := by simp [U,lower]
  have bound (t : ℝ) (ht : 0 ≤ t) : L t ≤ F t ∧ F t ≤ U t := by
    have lo := first_two K c t.toNNReal i A
    have hi := first_two K c t.toNNReal i Aᶜ
    have hA : MeasurableSet A := .of_discrete
    have prob : IsProbabilityMeasure (transition K c t.toNNReal i) := inferInstanceAs (IsProbabilityMeasure (mix K _ i))
    simp only [Real.coe_toNNReal _ ht,probReal_compl_eq_one_sub hA] at lo hi
    change lower c (1-a) (1-b) t ≤ 1-F t at hi
    exact ⟨lo,by change F t ≤ 1 - lower c (1-a) (1-b) t; linarith only [hi]⟩
  change HasDerivWithinAt F ((c : ℝ)*(b-a)) (Ici 0) 0
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hasDerivWithinAt_iff_tendsto_slope.mp (hL.hasDerivWithinAt (s := Ici 0)))
    (hasDerivWithinAt_iff_tendsto_slope.mp (hU.hasDerivWithinAt (s := Ici 0)))
  all_goals
    filter_upwards [self_mem_nhdsWithin] with t ht
    have pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
    simp only [slope_def_field,sub_zero,L0,U0,h0]
    apply div_le_div_of_nonneg_right _ pos.le
  · exact sub_le_sub_right (bound t pos.le).1 _
  · exact sub_le_sub_right (bound t pos.le).2 _

/-- At positive clock speed, stationarity in continuous time implies stationarity of
one proposal. The zero- and one-proposal terms already give the required bound. -/
theorem invariant_iff (K : Kernel E E) [IsMarkovKernel K] {c : ℝ≥0} (hc : 0<c)
    (π : Measure E) [IsProbabilityMeasure π] :
    (∀ t,(transition K c t).Invariant π) ↔ K.Invariant π := by
  constructor
  · intro stationary
    apply Measure.eq_of_le_of_measure_univ_eq _ (by simp)
    apply Measure.le_iff.mpr; intro A hA
    have integr (H : Kernel E E) [IsMarkovKernel H] : Integrable (fun i => (H i).real A) π :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun i => by
        rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have comp (H : Kernel E E) [IsMarkovKernel H] : (∫ i,(H i).real A ∂π)=(H ∘ₘ π).real A := by
      simp only [measureReal_def,Measure.bind_apply hA H.aemeasurable]
      exact integral_toReal (H.measurable_coe hA).aemeasurable (.of_forall (fun _ => measure_lt_top ..))
    let a := π.real A
    let b := (K ∘ₘ π).real A
    have bound (t : ℝ≥0) : lower c a b t ≤ a := by
      let prob : IsMarkovKernel (transition K c t) := inferInstanceAs (IsMarkovKernel (mix K _))
      have hh := integral_mono (((integr Kernel.id).add ((integr K).const_mul ((c:ℝ)*t))).const_mul (Real.exp (-(c*t:ℝ))))
        (integr (transition K c t)) (fun i => first_two K c t i A)
      change (∫ i, Real.exp (-(c*t:ℝ))*((Kernel.id i).real A+((c:ℝ)*t)*(K i).real A) ∂π) ≤ _ at hh
      rw [integral_const_mul,integral_add (integr Kernel.id) ((integr K).const_mul _),integral_const_mul,
        comp Kernel.id,comp K,comp (transition K c t),show (transition K c t) ∘ₘ π=π from stationary t] at hh
      simpa only [Measure.id_comp,lower,a,b,neg_mul] using hh
    have nonpos : (c:ℝ)*(b-a)≤0 := by
      apply le_of_tendsto (lower_deriv c a b).tendsto_slope_zero_right
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0<t at ht
      rw [zero_add,smul_eq_mul,show lower c a b 0 = a by simp [lower]]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht).le (sub_nonpos.mpr (bound ⟨t,ht.le⟩))
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right nonpos (show (0:ℝ)<c from hc))
  · intro inv t; exact invariant K inv _

end LeanQueueingTheory.Markov.Uniformization

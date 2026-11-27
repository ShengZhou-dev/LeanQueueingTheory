import LeanQueueingTheory.Markov.RandomMapChain
import LeanQueueingTheory.ContinuousTime.PoissonEpochLaw
import Mathlib.Probability.Kernel.Invariance

/-! # Uniformization of a countable-state stochastic kernel

The Poisson clock and the random transition maps live on a product space.
Their law gives the Poisson-weighted transition kernel and preserves each
invariant distribution of the discrete chain.
-/
namespace LeanQueueingTheory.Markov.Uniformization
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability LeanQueueingTheory.ContinuousTime
open RandomMapChain
open scoped ENNReal NNReal

variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]

noncomputable def mix (K : Kernel E E) (ν : Measure ℕ) : Kernel E E where
  toFun i := Measure.sum (fun n => ν {n} • (K^n) i)
  measurable' := Measurable.of_discrete

theorem mix_apply (K : Kernel E E) (ν : Measure ℕ) (i : E) {B : Set E} (hB : MeasurableSet B) :
    mix K ν i B = ∫⁻ n, (K^n) i B ∂ν := by
  change Measure.sum _ B = _
  simp only [Measure.sum_apply _ hB, Measure.smul_apply, smul_eq_mul,lintegral_countable']
  exact tsum_congr (fun n => mul_comm _ _)

theorem lintegral_mix (K : Kernel E E) (ν : Measure ℕ) (i : E) (f : E → ℝ≥0∞) :
    ∫⁻ j, f j ∂mix K ν i = ∫⁻ n, (∫⁻ j, f j ∂(K^n) i) ∂ν := by
  change (∫⁻ j, f j ∂Measure.sum _) = _
  rw [lintegral_sum_measure, lintegral_countable']
  simp_rw [lintegral_smul_measure, smul_eq_mul]
  exact tsum_congr (fun n => mul_comm _ _)

omit [Countable E] [MeasurableSingletonClass E] in
theorem pow_markov (K : Kernel E E) [IsMarkovKernel K] (n : ℕ) : IsMarkovKernel (K^n) := by
  induction n with
  | zero => exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | succ n ih => rw [_root_.pow_succ]; exact inferInstanceAs (IsMarkovKernel ((K^n) ∘ₖ K))

instance (K : Kernel E E) [IsMarkovKernel K] (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsMarkovKernel (mix K ν) where
  isProbabilityMeasure i := by
    have inst (n : ℕ) : IsMarkovKernel (K^n) := pow_markov K n
    constructor
    rw [mix_apply _ _ _ .univ]
    simp

/-- Poissonized transition at rate c after elapsed time t. -/
noncomputable def transition (K : Kernel E E) (c t : ℝ≥0) := mix K (Poisson.countLaw c t)

theorem transition_zero (K : Kernel E E) (c : ℝ≥0) : transition K c 0 = Kernel.id := by
  ext i B hB
  rw [transition, mix_apply _ _ _ hB]
  rw [Poisson.countLaw_zero_duration,lintegral_dirac]
  rfl

theorem transition_add (K : Kernel E E) (c s t : ℝ≥0) :
    transition K c (s+t) = (transition K c t) ∘ₖ (transition K c s) := by
  let μ := Poisson.countLaw c s
  let ν := Poisson.countLaw c t
  have hX : HasLaw (Prod.fst : ℕ × ℕ → ℕ) μ (μ.prod ν) := measurePreserving_fst.hasLaw
  have hY : HasLaw (Prod.snd : ℕ × ℕ → ℕ) ν (μ.prod ν) := measurePreserving_snd.hasLaw
  have hsum : HasLaw (fun z : ℕ × ℕ => z.1+z.2) (Poisson.countLaw c (s+t)) (μ.prod ν) := by
    rw [Poisson.countLaw,mul_add]
    exact (indepFun_prod (X := @id ℕ) (Y := @id ℕ) measurable_id measurable_id).hasLaw_add_poissonMeasure hX hY
  ext i B hB
  rw [transition, mix_apply _ _ _ hB, Kernel.comp_apply' _ _ _ hB]
  calc
    _ = ∫⁻ z : ℕ × ℕ, (K^(z.1+z.2)) i B ∂μ.prod ν :=
      (hsum.lintegral_comp (f := fun n => (K^n) i B) Measurable.of_discrete.aemeasurable).symm
    _ = ∫⁻ m, ∫⁻ n, (∫⁻ j, (K^n) j B ∂(K^m) i) ∂ν ∂μ := by
      rw [lintegral_prod _ Measurable.of_discrete.aemeasurable]
      simp_rw [Kernel.pow_add_apply_eq_lintegral _ _ _ _ hB]
    _ = _ := by
      change _ = ∫⁻ j, mix K ν j B ∂mix K μ i
      rw [lintegral_mix]
      congr 1
      funext m
      simp_rw [mix_apply K ν _ hB]
      exact lintegral_lintegral_swap (f := fun n j => (K^n) j B) Measurable.of_discrete.aemeasurable

theorem invariant (K : Kernel E E) {π : Measure E} (h : K.Invariant π) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] [SFinite π] : (mix K ν).Invariant π := by
  have hp (n : ℕ) : (K^n).Invariant π := by
    induction n with
    | zero => change Kernel.id ∘ₘ π = π; simp
    | succ n ih => exact ih.comp h
  ext B hB
  rw [Measure.bind_apply hB (mix K ν).aemeasurable]
  simp_rw [mix_apply _ _ _ hB]
  rw [lintegral_lintegral_swap (f := fun j n => (K^n) j B) Measurable.of_discrete.aemeasurable]
  have he (n : ℕ) : ∫⁻ j, (K^n) j B ∂π = π B := by
    rw [← Measure.bind_apply hB (K^n).aemeasurable]
    exact congrArg (fun m : Measure E => m B) (hp n)
  simp [he]

/-- A realization driven by Poisson proposals and independent discrete transitions. -/
def path {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (i : E) (t : ℝ≥0) (z : Ω × Maps E) :=
  state (N t z.1) i z.2

theorem path_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (K : Kernel E E) [IsMarkovKernel K] {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonProcess N c P) (i : E) (t : ℝ≥0) :
    HasLaw (path N i t) (transition K c t i) (P.prod (law K)) := by
  have hm : Measurable (fun z : ℕ × Maps E => state z.1 i z.2) :=
    measurable_from_prod_countable_right (fun n => measurable_state n i)
  have hx : Measurable (path N i t) := hm.comp (((hN.measurable t).comp measurable_fst).prodMk measurable_snd)
  refine ⟨hx.aemeasurable, Measure.ext (fun B hB => ?_)⟩
  rw [Measure.map_apply hx hB, Measure.prod_apply (hx hB), transition, mix_apply _ _ _ hB]
  have he (w : Ω) : law K (Prod.mk w ⁻¹' (path N i t ⁻¹' B)) = (K^(N t w)) i B :=
    (state_law K (N t w) i).measure_eq (p := fun y => y ∈ B) hB
  simp_rw [he]
  exact (hN.count_law t).lintegral_comp (f := fun n => (K^n) i B) Measurable.of_discrete.aemeasurable

end LeanQueueingTheory.Markov.Uniformization

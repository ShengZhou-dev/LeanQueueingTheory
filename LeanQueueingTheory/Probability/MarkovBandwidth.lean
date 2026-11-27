import LeanQueueingTheory.Probability.MatrixGrowth
import LeanQueueingTheory.Probability.BandwidthLimits
import LeanQueueingTheory.Markov.RandomMapChain
import LeanQueueingTheory.Markov.InvariantUniqueness
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Effective bandwidth of a finite Markov source (textbook example 8.3)

A slot earns the traffic associated with its initial state. Successive slots
use the actual trajectory driven by independent transition maps. Conditioning
on the first state transition produces the tilted matrix at each step. -/
namespace LeanQueueingTheory.Probability.MarkovBandwidth
open ProbabilityTheory MeasureTheory Set Matrix Finset Real Filter
open LeanQueueingTheory.Markov.RandomMapChain LeanQueueingTheory.Probability.IidSequence
open LeanQueueingTheory.Probability.LargeDeviations
open scoped Matrix Topology
variable {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]

def traffic (a : I → ℝ) : ℕ → I × Maps I → ℝ
  | 0, _ => 0
  | n+1, (i,w) => a i + traffic a n (w 0 i,suffix 1 w)

omit [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem traffic_path (a : I → ℝ) (n : ℕ) (i : I) (w : Maps I) :
    traffic a n (i,w) = ∑ k ∈ range n, a (state k i w) := by
  induction n generalizing i w with
  | zero => simp [traffic]
  | succ n ih =>
    rw [traffic,ih,sum_range_succ',add_comm]
    rfl

omit [DecidableEq I] in
theorem measurable_traffic (a : I → ℝ) (n : ℕ) : Measurable (traffic a n) := by
  apply measurable_from_prod_countable_right
  intro i
  simp_rw [traffic_path]
  fun_prop (disch := exact Measurable.of_discrete)

variable (K : Kernel I I) [IsMarkovKernel K]
noncomputable def tilted (a : I → ℝ) (θ : ℝ) : Matrix I I ℝ :=
  fun i j => exp (θ*a i) * (K i).real {j}

omit [DecidableEq I] in
theorem integrable_traffic (a : I → ℝ) (θ : ℝ) (ν : Measure (I × Maps I)) [IsFiniteMeasure ν] (n : ℕ) :
    Integrable (fun z => exp (θ*traffic a n z)) ν := by
  let M := ∑ i, |θ*a i|
  apply Integrable.of_bound ((measurable_exp.comp (measurable_const.mul (measurable_traffic a n))).aestronglyMeasurable)
    (exp ((n:ℝ)*M))
  apply ae_of_all
  rintro ⟨i,w⟩
  change ‖exp (θ*traffic a n (i,w))‖ ≤ exp ((n:ℝ)*M)
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp,traffic_path,Finset.mul_sum]
  calc
    _ ≤ ∑ _k ∈ range n, M := sum_le_sum fun k _ => (le_abs_self _).trans
      (single_le_sum (fun j _ => abs_nonneg (θ*a j)) (mem_univ (state k i w)))
    _ = _ := by simp [nsmul_eq_mul]

theorem transform_row (a : I → ℝ) (θ : ℝ) (n : ℕ) (i : I) :
    (∫ w, exp (θ*traffic a n (i,w)) ∂law K) = ∑ j, (tilted K a θ ^ n) i j := by
  induction n generalizing i with
  | zero => simp [traffic,Matrix.one_apply]
  | succ n ih =>
    let f := fun z : I × Maps I => exp (θ*traffic a n z)
    have hf : Measurable f := measurable_exp.comp (measurable_const.mul (measurable_traffic a n))
    have hstep := (state_tail K 1 i).integral_comp hf.aestronglyMeasurable
    change (∫ w, f (w 0 i,suffix 1 w) ∂law K) = ∫ z, f z ∂((K^1) i).prod (law K) at hstep
    rw [pow_one,integral_prod f (integrable_traffic a θ _ n),integral_fintype (μ := K i) .of_finite] at hstep
    simp only [traffic,mul_add,Real.exp_add,integral_const_mul]
    rw [show (∫ w, exp (θ*traffic a n (w 0 i,suffix 1 w)) ∂law K) = _ from hstep]
    simp only [f,ih,smul_eq_mul,pow_succ',Matrix.mul_apply,tilted]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [←Finset.mul_sum,mul_assoc]

theorem mgf_eq (a : I → ℝ) (θ : ℝ) (ν : Measure I) [IsProbabilityMeasure ν] (n : ℕ) :
    mgf (traffic a n) (ν.prod (law K)) θ =
      MatrixGrowth.weighted (fun i => ν.real {i}) (tilted K a θ ^ n) := by
  rw [mgf,integral_prod _ (integrable_traffic a θ _ n),integral_fintype .of_finite]
  simp [MatrixGrowth.weighted,transform_row,smul_eq_mul]

/-- The logarithmic spectral-radius formula holds for any strictly positive
initial law. Irreducibility is therefore only needed to ensure full support
when the source is initialized with its stationary law. -/
theorem spectral_bandwidth [Nonempty I] (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) {θ : ℝ} (hθ : 0<θ)
    (ν : Measure I) [IsProbabilityMeasure ν] (hp : ∀ i, 0 < ν.real {i}) :
    HasEffectiveBandwidth (traffic a) (ν.prod (law K)) θ (log (MatrixGrowth.radius (tilted K a θ)) / θ) := by
  let A := tilted K a θ
  let P := ν.prod (law K)
  have hn : ∑ i, ν.real {i} = 1 := by rw [sum_measureReal_singleton]; simp
  have hA (i j : I) : 0 ≤ A i j := mul_nonneg (exp_pos _).le measureReal_nonneg
  have hroot := MatrixGrowth.weighted_root A hA (fun i => ν.real {i}) hp hn
  have eq (n : ℕ) : MatrixGrowth.weighted (fun i => ν.real {i}) (A^n) = mgf (traffic a n) P θ :=
    (mgf_eq K a θ ν n).symm
  simp_rw [eq] at hroot
  have hlower (n : ℕ) : 1 ≤ mgf (traffic a n) P θ := by
    have h (z : I × Maps I) : 1 ≤ exp (θ*traffic a n z) := by
      rcases z with ⟨i,w⟩
      rw [one_le_exp_iff,traffic_path]
      exact mul_nonneg hθ.le (sum_nonneg fun j _ => ha _)
    simpa [mgf] using integral_mono (integrable_const (μ := P) (1:ℝ)) (integrable_traffic a θ P n) h
  have hr : 1 ≤ MatrixGrowth.radius A := ge_of_tendsto' hroot (fun n =>
    Real.one_le_rpow (hlower n) (by positivity))
  have hlog := (Real.continuousAt_log (lt_of_lt_of_le zero_lt_one hr).ne').tendsto.comp hroot
  apply (hlog.div_const θ).congr
  intro n
  change log ((mgf (traffic a n) P θ)^(1/(n:ℝ))) / θ = log (mgf (traffic a n) P θ) / θ / n
  rw [Real.log_rpow (lt_of_lt_of_le zero_lt_one (hlower n))]
  ring

theorem stationary_spectral [Nonempty I] (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    {θ : ℝ} (hθ : 0<θ) (ν : Measure I) [IsProbabilityMeasure ν] (hν : K.Invariant ν)
    (hirr : ∀ i j, Relation.ReflTransGen (fun u v : I => 0 < K u {v}) i j) :
    HasEffectiveBandwidth (traffic a) (ν.prod (law K)) θ (log (MatrixGrowth.radius (tilted K a θ)) / θ) := by
  have hn : ∑ i, ν.real {i} = 1 := by rw [sum_measureReal_singleton]; simp
  obtain ⟨i,hi⟩ : ∃ i, 0 < ν.real {i} := by
    by_contra! h
    have hh := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    linarith
  apply spectral_bandwidth K a ha hθ ν
  intro j
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  exact (LeanQueueingTheory.Markov.invariant_positive K ν hν
    (ENNReal.toReal_pos_iff.mp hi).1 (hirr i j)).ne'

end LeanQueueingTheory.Probability.MarkovBandwidth

import LeanQueueingTheory.Queue.BatchDurations
import LeanQueueingTheory.Queue.ThresholdLabels
import LeanQueueingTheory.Probability.ZeroInflatedExponential
import Mathlib.MeasureTheory.Group.Convolution

/-! # Waiting during the accumulation phase of an N-policy queue

A customer in position j waits for the remaining interarrival gaps and for the
services of its j predecessors. Mixing the actual independent sums over the
uniform positions gives (6.7.59), including coinciding transform values. -/
namespace LeanQueueingTheory.Queue.ThresholdPolicy
open MeasureTheory ProbabilityTheory Set Real StationaryWorkload Probability.RandomCountSum BatchDurations
open scoped NNReal ENNReal MeasureTheory

theorem conv_lst (A B : Measure ℝ≥0) [IsProbabilityMeasure A] [IsProbabilityMeasure B] (s : ℝ) :
    lst (A ∗ B) s = lst A s * lst B s := by
  rw [lst,Measure.conv,integral_map (by fun_prop) (by fun_prop)]
  simp only [NNReal.coe_add,mul_add,exp_add]
  exact integral_prod_mul (fun a : ℝ≥0 => exp (-s*a)) (fun b : ℝ≥0 => exp (-s*b))

theorem conv_mean (A B : Measure ℝ≥0) [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (ha : Integrable (fun a : ℝ≥0 => (a:ℝ)) A) (hb : Integrable (fun b : ℝ≥0 => (b:ℝ)) B) :
    Integrable (fun b : ℝ≥0 => (b:ℝ)) (A ∗ B) ∧ mean (A ∗ B) = mean A + mean B := by
  have hi := (ha.comp_fst B).add (hb.comp_snd A)
  constructor
  · rw [Measure.conv,integrable_map_measure (by fun_prop) (by fun_prop)]
    exact hi
  · rw [mean,Measure.conv,integral_map (by fun_prop) (by fun_prop)]
    change (∫ z : ℝ≥0 × ℝ≥0, (z.1:ℝ)+(z.2:ℝ) ∂A.prod B) = _
    rw [integral_add (ha.comp_fst B) (hb.comp_snd A),integral_fun_fst,integral_fun_snd]
    simp [mean]

variable (A B : Measure ℝ≥0) [IsProbabilityMeasure A] [IsProbabilityMeasure B] (N : ℕ)

noncomputable def beforeActivation : Kernel ℕ ℝ≥0 where
  toFun j := (sums A (N-1-j)) ∗ (sums B j)
  measurable' := measurable_of_countable _
instance : IsMarkovKernel (beforeActivation A B N) := ⟨fun j => by dsimp [beforeActivation]; infer_instance⟩

noncomputable def sleeping := beforeActivation A B N ∘ₘ VacationBacklog.extra (Measure.dirac N)

theorem positions_probability (hN : 0<N) : IsProbabilityMeasure (VacationBacklog.extra (Measure.dirac N)) :=
  VacationBacklog.probability _ (integrable_dirac (by simp)) (by simpa using (Nat.cast_pos (α := ℝ)).mpr hN)

theorem sleeping_transform (hN : 0<N) {s : ℝ} (hs : 0≤s) :
    lst (sleeping A B N) s = (∑ j ∈ Finset.range N, (lst A s)^(N-1-j)*(lst B s)^j)/N := by
  let := positions_probability N hN
  have hi : Integrable (fun b : ℝ≥0 => exp (-s*b)) (sleeping A B N) := by
    unfold sleeping
    apply Integrable.of_bound (by fun_prop) 1
    exact ae_of_all _ fun b => by
      simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) b.coe_nonneg
  rw [lst,sleeping,Probability.Randomization.expectation _ _ hi,label_integral]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change lst (sums A (N-1-j) ∗ sums B j) s = _
  rw [conv_lst,fixed_lst,fixed_lst]

theorem sleeping_mean (hN : 0<N) (ha : Integrable (fun b : ℝ≥0 => (b:ℝ)) A)
    (hb : Integrable (fun b : ℝ≥0 => (b:ℝ)) B) :
    Integrable (fun b : ℝ≥0 => (b:ℝ)) (sleeping A B N) ∧
      mean (sleeping A B N) = ((N:ℝ)-1)/2*(mean A+mean B) := by
  let C := VacationBacklog.extra (Measure.dirac N)
  let := positions_probability N hN
  have hc : Integrable (fun j : ℕ => (j:ℝ)) C :=
    (VacationBacklog.mean_extra _ (integrable_dirac (by simp))
      (by simpa using (Nat.cast_pos (α := ℝ)).mpr hN) (integrable_dirac (by simp))).1
  have rev : Integrable (fun j : ℕ => ((N-1-j:ℕ):ℝ)) C := Integrable.of_bound
    Measurable.of_discrete.aestronglyMeasurable N (ae_of_all _ fun j => by simp; omega)
  have e (j : ℕ) := conv_mean _ _ (fixed_mean A (N-1-j) ha).1 (fixed_mean B j hb).1
  have m (j : ℕ) : mean (beforeActivation A B N j) = ((N-1-j:ℕ):ℝ)*mean A+(j:ℝ)*mean B := by
    change mean (sums A _ ∗ sums B _) = _
    rw [(e j).2,(fixed_mean A _ ha).2,(fixed_mean B _ hb).2]
  have hi : Integrable (fun b : ℝ≥0 => (b:ℝ)) (sleeping A B N) := by
    apply (Measure.integrable_comp_iff (by fun_prop)).mpr
    refine ⟨ae_of_all _ fun j => (e j).1,?_⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]
    change Integrable (fun j => mean (beforeActivation A B N j)) C
    simp_rw [m]
    exact (rev.mul_const _).add (hc.mul_const _)
  refine ⟨hi,?_⟩
  rw [mean,sleeping,Probability.Randomization.expectation _ _ hi]
  change (∫ j, mean (beforeActivation A B N j) ∂C) = _
  simp_rw [m]
  rw [integral_add (rev.mul_const _) (hc.mul_const _),integral_mul_const,integral_mul_const]
  have hs : ∀ᵐ j ∂C, j<N := by
    change ∀ᵐ j ∂VacationBacklog.extra (Measure.dirac N), j<N
    rw [labels]
    exact ae_cond_of_forall_mem (Finset.range N).measurableSet (fun j hj => Finset.mem_range.mp hj)
  have he : (∫ j, ((N-1-j:ℕ):ℝ) ∂C) = (N:ℝ)-1-(∫ j : ℕ, (j:ℝ) ∂C) := by
    have hh := integral_congr_ae (hs.mono fun j hj =>
      (show ((N-1-j:ℕ):ℝ) = (N:ℝ)-1-j by rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]; simp))
    rw [hh,integral_sub (integrable_const _) hc]
    simp
  rw [he,(moments N hN).1]
  ring

noncomputable def exponentialGap (r : ℝ) := (expMeasure r).map Real.toNNReal

theorem gap_nonneg {r : ℝ} (hr : 0<r) : ∀ᵐ x ∂expMeasure r, 0≤x := by
  let := isProbabilityMeasure_expMeasure hr
  have h : expMeasure r (Iic 0) = 0 := by
    rw [←ofReal_measureReal,←cdf_eq_real,cdf_expMeasure_eq hr]; simp
  exact (show ∀ᵐ x ∂expMeasure r, 0<x from by rw [ae_iff]; simpa only [not_lt,Set.Iic] using h).mono fun _ hx => hx.le

theorem exponential_gap_lst {r s : ℝ} (hr : 0<r) (hs : 0≤s) : lst (exponentialGap r) s = r/(r+s) := by
  rw [lst,exponentialGap,integral_map (by fun_prop) (by fun_prop)]
  have e := Probability.ZeroInflatedExponential.laplace (1:unitInterval) hr hs
  simp [Probability.ZeroInflatedExponential.law] at e
  rw [←e]
  apply integral_congr_ae
  filter_upwards [gap_nonneg hr] with x hx
  simp [Real.coe_toNNReal _ hx,neg_mul]

theorem exponential_gap_mean {r : ℝ} (hr : 0<r) :
    Integrable (fun b : ℝ≥0 => (b:ℝ)) (exponentialGap r) ∧ mean (exponentialGap r) = 1/r := by
  have e : (fun x : ℝ => (x.toNNReal:ℝ)) =ᵐ[expMeasure r] id := (gap_nonneg hr).mono fun x hx => Real.coe_toNNReal x hx
  constructor
  · rw [exponentialGap,integrable_map_measure (by fun_prop) (by fun_prop)]
    exact ((show Integrable (fun x : ℝ => x) (expMeasure r) by simpa using Probability.Exponential.integrable_power hr 1).congr e.symm)
  · rw [mean,exponentialGap,integral_map (by fun_prop) (by fun_prop),integral_congr_ae e]
    exact Probability.Exponential.mean hr

end LeanQueueingTheory.Queue.ThresholdPolicy

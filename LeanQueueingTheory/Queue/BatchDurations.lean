import LeanQueueingTheory.Probability.RandomCountSum
import LeanQueueingTheory.Queue.RandomServiceCycles
import LeanQueueingTheory.Queue.StationaryWorkload
import Mathlib.Probability.Moments.Variance

/-! # The total service required by a batch of independent customers -/
namespace LeanQueueingTheory.Queue.BatchDurations
open MeasureTheory ProbabilityTheory Probability.RandomCountSum StationaryWorkload Real
open scoped NNReal
variable (B : Measure ℝ≥0) [IsProbabilityMeasure B]

noncomputable def second (B : Measure ℝ≥0) := ∫ x : ℝ≥0, (x:ℝ)^2 ∂B

theorem fixed_mean (n : ℕ) (hi : Integrable (fun b : ℝ≥0 => (b:ℝ)) B) :
    Integrable (fun b : ℝ≥0 => (b:ℝ)) (sums B n) ∧ mean (sums B n) = n*mean B := by
  let P := Measure.pi (fun _ : Fin n => B)
  have h (i : Fin n) : Integrable (fun x : Fin n → ℝ≥0 => (x i:ℝ)) P :=
    (measurePreserving_eval _ i).integrable_comp_of_integrable hi
  constructor
  · change Integrable _ (P.map _)
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def,NNReal.coe_sum] using integrable_finsetSum Finset.univ (fun i _ => h i)
  · change (∫ b : ℝ≥0, (b:ℝ) ∂P.map _) = _
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [NNReal.coe_sum,integral_finsetSum _ (fun i _ => h i)]
    have he (i : Fin n) : (∫ x : Fin n → ℝ≥0, (x i:ℝ) ∂P) = mean B :=
      (measurePreserving_eval (fun _ : Fin n => B) i).hasLaw.integral_comp (f := fun b : ℝ≥0 => (b:ℝ)) hi.aestronglyMeasurable
    simp [he]

theorem fixed_second (n : ℕ) (h₂ : Integrable (fun b : ℝ≥0 => (b:ℝ)^2) B) :
    Integrable (fun b : ℝ≥0 => (b:ℝ)^2) (sums B n) ∧
    second (sums B n) = n * second B + (n:ℝ)*((n:ℝ)-1)*(mean B)^2 := by
  let P := Measure.pi (fun _ : Fin n => B)
  let h := (memLp_two_iff_integrable_sq (by fun_prop)).mpr h₂
  have hp (i : Fin n) : MemLp (fun x : Fin n → ℝ≥0 => (x i:ℝ)) 2 P :=
    h.comp_measurePreserving (measurePreserving_eval _ i)
  have hs : MemLp (fun b : ℝ≥0 => (b:ℝ)) 2 (sums B n) := by
    change MemLp _ _ (P.map _)
    rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def,NNReal.coe_sum] using memLp_finsetSum Finset.univ (fun i _ => hp i)
  refine ⟨(memLp_two_iff_integrable_sq (by fun_prop)).mp hs,?_⟩
  have hv := variance_sum_pi (μ := fun _ : Fin n => B) (fun _ => h)
  have e : variance (fun b : ℝ≥0 => (b:ℝ)) (sums B n) = n * variance (fun b : ℝ≥0 => (b:ℝ)) B := by
    change variance _ (P.map _) = _
    rw [variance_map (by fun_prop) (by fun_prop)]
    have eq : (∑ i : Fin n, fun x : Fin n → ℝ≥0 => (x i:ℝ)) = (fun x => ∑ i, (x i:ℝ)) := by ext x; simp
    rw [eq] at hv
    simpa [Function.comp_def,NNReal.coe_sum,P] using hv
  rw [variance_eq_sub hs,variance_eq_sub h] at e
  change second (sums B n) - (mean (sums B n))^2 = n*(second B-(mean B)^2) at e
  rw [(fixed_mean B n (h.integrable one_le_two)).2] at e
  linarith only [e,show (n:ℝ)*(second B-mean B^2)+(n*mean B)^2 =
    n*second B+n*(n-1)*mean B^2 by ring]

theorem fixed_lst (n : ℕ) (s : ℝ) : lst (sums B n) s = (lst B s)^n := by
  change (∫ b : ℝ≥0, exp (-s*b) ∂(Measure.pi (fun _ : Fin n => B)).map _) = _
  rw [integral_map (by fun_prop) (by fun_prop)]
  simpa only [NNReal.coe_sum,lst] using RandomServiceCycles.subtree_sum B s n

variable (C : Measure ℕ) [IsProbabilityMeasure C]

theorem compound_lst {s : ℝ} (hs : 0≤s) : lst (sums B ∘ₘ C) s = ∫ n, (lst B s)^n ∂C := by
  apply Probability.RandomCountSum.transform B C (fun b : ℝ≥0 => exp (-s*(b:ℝ))) (by fun_prop) (by simp)
    (fun x y => by simp [mul_add,exp_add])
  apply Integrable.of_bound (by fun_prop) 1
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) x.coe_nonneg

theorem compound_mean (hi : Integrable (fun b : ℝ≥0 => (b:ℝ)) B) (hc : Integrable (fun n : ℕ => (n:ℝ)) C) :
    Integrable (fun b : ℝ≥0 => (b:ℝ)) (sums B ∘ₘ C) ∧
      mean (sums B ∘ₘ C) = (∫ n : ℕ, (n:ℝ) ∂C)*mean B := by
  have e (n : ℕ) := fixed_mean B n hi
  have hint : Integrable (fun b : ℝ≥0 => (b:ℝ)) (sums B ∘ₘ C) := by
    apply (Measure.integrable_comp_iff (by fun_prop)).mpr
    refine ⟨ae_of_all _ fun n => (e n).1,?_⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]
    change Integrable (fun n => mean (sums B n)) C
    simp_rw [(e _).2]
    exact hc.mul_const _
  refine ⟨hint,?_⟩
  rw [mean,Probability.Randomization.expectation _ _ hint]
  change (∫ n, mean (sums B n) ∂C) = _
  simp_rw [(e _).2]
  rw [integral_mul_const]

theorem compound_second (h₂ : Integrable (fun b : ℝ≥0 => (b:ℝ)^2) B)
    (hc : Integrable (fun n : ℕ => (n:ℝ)) C) (hc₂ : Integrable (fun n : ℕ => (n:ℝ)^2) C) :
    Integrable (fun b : ℝ≥0 => (b:ℝ)^2) (sums B ∘ₘ C) ∧
    second (sums B ∘ₘ C) = (∫ n : ℕ, (n:ℝ) ∂C)*second B +
      ((∫ n : ℕ, (n:ℝ)^2 ∂C)-(∫ n : ℕ, (n:ℝ) ∂C))*(mean B)^2 := by
  have e (n : ℕ) : second (sums B n) = (n:ℝ)*second B+((n:ℝ)^2-n)*(mean B)^2 := by
    rw [(fixed_second B n h₂).2]; ring
  have hint : Integrable (fun b : ℝ≥0 => (b:ℝ)^2) (sums B ∘ₘ C) := by
    apply (Measure.integrable_comp_iff (by fun_prop)).mpr
    refine ⟨ae_of_all _ fun n => (fixed_second B n h₂).1,?_⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
    change Integrable (fun n => second (sums B n)) C
    simp_rw [e]
    exact (hc.mul_const _).add ((hc₂.sub hc).mul_const _)
  refine ⟨hint,?_⟩
  rw [second,Probability.Randomization.expectation _ _ hint]
  change (∫ n, second (sums B n) ∂C) = _
  simp_rw [e]
  have hdiff : Integrable (fun n : ℕ => (n:ℝ)^2-n) C := hc₂.sub hc
  rw [integral_add (hc.mul_const _) (hdiff.mul_const _),integral_mul_const,integral_mul_const,integral_sub hc₂ hc]

end LeanQueueingTheory.Queue.BatchDurations

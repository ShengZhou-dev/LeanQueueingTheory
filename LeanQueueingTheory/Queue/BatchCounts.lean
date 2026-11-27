import LeanQueueingTheory.Queue.BatchWaiting

/-! # Compound batch-arrival counts during one service

The summands are batch sizes and the number of batches is mixed Poisson.
The count-law moments follow from the same independent-sum construction
as the total service requirement of a batch. -/
namespace LeanQueueingTheory.Queue.BatchWaiting
open MeasureTheory ProbabilityTheory Set StationaryWorkload BatchDurations Probability
open Randomization RandomCountSum VacationEmbedded
open scoped NNReal

noncomputable def countDuration (C : Measure ℕ) := C.map (fun n : ℕ => (n:ℝ≥0))
instance (C : Measure ℕ) [IsProbabilityMeasure C] : IsProbabilityMeasure (countDuration C) :=
  Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable

theorem cast_sums (C : Measure ℕ) [IsProbabilityMeasure C] (K : Measure ℕ) :
    countDuration (sums C ∘ₘ K) = sums (countDuration C) ∘ₘ K := by
  rw [countDuration,Measure.map_comp _ _ Measurable.of_discrete]
  congr 1
  ext1 n
  rw [Kernel.map_apply _ Measurable.of_discrete]
  change (Measure.map (fun x : Fin n → ℕ => ∑ i, x i) (Measure.pi (fun _ => C))).map _ =
    (Measure.pi (fun _ : Fin n => countDuration C)).map _
  have m := measurePreserving_pi (fun _ : Fin n => C) (fun _ => countDuration C)
    (fun _ => (show MeasurePreserving (fun k : ℕ => (k:ℝ≥0)) C (countDuration C) from ⟨Measurable.of_discrete,rfl⟩))
  rw [←m.map_eq,Measure.map_map (by fun_prop) m.measurable,Measure.map_map Measurable.of_discrete (by fun_prop)]
  congr 1
  ext x
  simp

theorem cast_mean (C : Measure ℕ) : mean (countDuration C) = sizeMean C := by
  rw [mean,countDuration,integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  simp [sizeMean]
theorem cast_second (C : Measure ℕ) : second (countDuration C) = sizeSecond C := by
  rw [second,countDuration,integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  simp [sizeSecond]

theorem cast_integrable (C : Measure ℕ) (p : ℕ) :
    Integrable (fun b : ℝ≥0 => (b:ℝ)^p) (countDuration C) ↔ Integrable (fun n : ℕ => (n:ℝ)^p) C := by
  rw [countDuration,integrable_map_measure (by fun_prop) Measurable.of_discrete.aemeasurable]
  simp [Function.comp_def]

theorem sum_count_mean (C K : Measure ℕ) [IsProbabilityMeasure C] [IsProbabilityMeasure K]
    (hc : Integrable (fun n : ℕ => (n:ℝ)) C) (hk : Integrable (fun n : ℕ => (n:ℝ)) K) :
    Integrable (fun n : ℕ => (n:ℝ)) (sums C ∘ₘ K) ∧ sizeMean (sums C ∘ₘ K) = sizeMean K*sizeMean C := by
  have ic : Integrable (fun b : ℝ≥0 => (b:ℝ)) (countDuration C) := by
    simpa using (cast_integrable C 1).mpr (by simpa using hc)
  have h := compound_mean _ _ ic hk
  rw [←cast_sums,cast_mean,cast_mean] at h
  exact ⟨by simpa using (cast_integrable _ 1).mp (by simpa using h.1),h.2⟩

theorem sum_count_second (C K : Measure ℕ) [IsProbabilityMeasure C] [IsProbabilityMeasure K]
    (hc₂ : Integrable (fun n : ℕ => (n:ℝ)^2) C) (hk : Integrable (fun n : ℕ => (n:ℝ)) K)
    (hk₂ : Integrable (fun n : ℕ => (n:ℝ)^2) K) :
    Integrable (fun n : ℕ => (n:ℝ)^2) (sums C ∘ₘ K) ∧ sizeSecond (sums C ∘ₘ K) =
      sizeMean K*sizeSecond C+(sizeSecond K-sizeMean K)*(sizeMean C)^2 := by
  have h := compound_second _ _ ((cast_integrable C 2).mpr hc₂) hk hk₂
  rw [←cast_sums,cast_second,cast_second,cast_mean] at h
  exact ⟨(cast_integrable _ 2).mp h.1,h.2⟩

variable (B : Measure ℝ≥0) [IsProbabilityMeasure B] (C : Measure ℕ) [IsProbabilityMeasure C] (r : ℝ≥0)
noncomputable def duringService := sums C ∘ₘ (arrivals r ∘ₘ B)
instance : IsProbabilityMeasure (duringService B C r) := by unfold duringService; infer_instance

theorem service_count_transform {z : ℝ} (hz : z ∈ Icc 0 1) :
    G (duringService B C r) z = lst B (r*(1-G C z)) := by
  have hu : G C z ∈ Icc 0 1 := by
    refine ⟨integral_nonneg (fun n => pow_nonneg hz.1 n),?_⟩
    calc
      _ ≤ ∫ _ : ℕ, (1:ℝ) ∂C := integral_mono (integral_power C measurable_id hz) (integrable_const _)
        (fun n => pow_le_one₀ hz.1 hz.2 (n := n))
      _ = _ := by simp
  unfold duringService G
  rw [count_pgf _ _ hz]
  change (∫ n : ℕ, (G C z)^n ∂(arrivals r ∘ₘ B)) = lst B ((r:ℝ)*(1-G C z))
  rw [service_pgf _ _ hu]
  simp [lst,G,neg_mul]

theorem mixed_second (hi : Integrable (fun b : ℝ≥0 => (b:ℝ)) B)
    (h₂ : Integrable (fun b : ℝ≥0 => (b:ℝ)^2) B) :
    Integrable (fun n : ℕ => (n:ℝ)^2) (arrivals r ∘ₘ B) ∧
    sizeSecond (arrivals r ∘ₘ B) = (r:ℝ)^2*second B+r*mean B := by
  have inner (b : ℝ≥0) : (∫ n : ℕ, (n:ℝ)^2 ∂arrivals r b) = (r:ℝ)^2*(b:ℝ)^2+r*b := by
    change (∫ n : ℕ, (n:ℝ)^2 ∂poissonMeasure (r*b)) = _
    rw [Poisson.secondMoment,NNReal.coe_mul,mul_pow]
  have int (b : ℝ≥0) : Integrable (fun n : ℕ => (n:ℝ)^2) (arrivals r b) := Poisson.integrable_count_sq _
  have hi' : Integrable (fun n : ℕ => (n:ℝ)^2) (arrivals r ∘ₘ B) := by
    apply (Measure.integrable_comp_iff Measurable.of_discrete.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ int,?_⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ)),inner]
    exact (h₂.const_mul _).add (hi.const_mul _)
  refine ⟨hi',?_⟩
  rw [sizeSecond,expectation _ _ hi']
  simp_rw [inner]
  rw [integral_add (h₂.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul]
  rfl

theorem count_moments (hi : Integrable (fun b : ℝ≥0 => (b:ℝ)) B)
    (h₂ : Integrable (fun b : ℝ≥0 => (b:ℝ)^2) B)
    (hc : Integrable (fun n : ℕ => (n:ℝ)) C) (hc₂ : Integrable (fun n : ℕ => (n:ℝ)^2) C) :
    let A := duringService B C r
    Integrable (fun n : ℕ => (n:ℝ)) A ∧ Integrable (fun n : ℕ => (n:ℝ)^2) A ∧
    sizeMean A = (r:ℝ)*mean B*sizeMean C ∧
    sizeSecond A = (r:ℝ)*mean B*sizeSecond C + (r:ℝ)^2*second B*(sizeMean C)^2 := by
  intro A
  have i := integrable_service_count B r hi
  have m := mixed_second B r hi h₂
  have e := sum_count_mean C _ hc i
  have f := sum_count_second C _ hc₂ i m.1
  have v : sizeMean (arrivals r ∘ₘ B) = (r:ℝ)*mean B := service_count_mean B r hi
  rw [v] at e
  rw [v,m.2,add_sub_cancel_right] at f
  exact ⟨e.1,f.1,e.2,f.2⟩

end LeanQueueingTheory.Queue.BatchWaiting

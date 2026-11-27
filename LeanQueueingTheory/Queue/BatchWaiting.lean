import LeanQueueingTheory.Queue.BatchDurations
import LeanQueueingTheory.Queue.ThresholdWaiting

/-! # Waiting as a typical customer of a Poisson batch

The previous batches contribute the stationary workload. Within the arriving
batch, each possible customer position carries one unit of sampling mass.
The services preceding that position give an independent compound sum. -/
namespace LeanQueueingTheory.Queue.BatchWaiting
open MeasureTheory ProbabilityTheory Set Real StationaryWorkload BatchDurations ThresholdPolicy
open Probability.RandomCountSum VacationEmbedded
open scoped NNReal MeasureTheory
variable (B : Measure ℝ≥0) [IsProbabilityMeasure B] (C : Measure ℕ) [IsProbabilityMeasure C]

noncomputable def sizeMean (C : Measure ℕ) := ∫ n : ℕ, (n:ℝ) ∂C
noncomputable def sizeSecond (C : Measure ℕ) := ∫ n : ℕ, (n:ℝ)^2 ∂C
noncomputable def batchService := sums B ∘ₘ C
noncomputable def priorServices := sums B ∘ₘ VacationBacklog.extra C
noncomputable def customerWait (O : Measure ℝ≥0) := O ∗ priorServices B C

instance : IsProbabilityMeasure (batchService B C) := by unfold batchService; infer_instance

theorem lst_mem {s : ℝ} (hs : 0≤s) : lst B s ∈ Icc 0 1 := by
  refine ⟨integral_nonneg (fun _ => (exp_pos _).le),?_⟩
  calc
    _ ≤ ∫ _ : ℝ≥0, (1:ℝ) ∂B := integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
      (integrable_const _) (ae_of_all _ fun b => exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) b.coe_nonneg))
    _ = _ := by simp

theorem lst_lt_one {s : ℝ} (hs : 0<s) (hm : 0<mean B) : lst B s<1 := by
  apply (lst_mem B hs.le).2.lt_of_ne
  intro h
  have hbound (b : ℝ≥0) : exp (-s*b) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) b.coe_nonneg)
  have hi : Integrable (fun b : ℝ≥0 => exp (-s*b)) B := Integrable.of_bound (by fun_prop) 1
    (ae_of_all _ fun b => by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact hbound b)
  have z : (∫ b : ℝ≥0, 1-exp (-s*b) ∂B) = 0 := by
    rw [integral_sub (integrable_const 1) hi]; simpa [lst] using sub_eq_zero.mpr h.symm
  have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun b => sub_nonneg.mpr (hbound b))
    ((integrable_const (1:ℝ)).sub hi)).mp z
  have e : (fun b : ℝ≥0 => (b:ℝ)) =ᵐ[B] 0 := he.mono fun b hb => by
    change 1-exp (-s*b) = 0 at hb
    have v := exp_injective (by simpa only [exp_zero] using (sub_eq_zero.mp hb).symm : exp (-s*(b:ℝ)) = exp 0)
    exact (mul_eq_zero.mp v).resolve_left (neg_ne_zero.mpr hs.ne')
  exact hm.ne' (by simpa [mean] using integral_congr_ae e)

variable (O : Measure ℝ≥0) [IsProbabilityMeasure O] {r : ℝ}

/-- Formulas (6.5.8) and (6.5.12) multiplied on the independent product
of batch workload and the selected number of preceding services. -/
theorem transform (h : Stationary O (batchService B C) r) (hr : 0≤r)
    (hi : Integrable (fun b : ℝ≥0 => (b:ℝ)) B) (hm : 0<mean B)
    (hc : Integrable (fun n : ℕ => (n:ℝ)) C) (hg : 0<sizeMean C)
    (stable : r*(sizeMean C*mean B)<1) {s : ℝ} (hs : 0<s) :
    lst (customerWait B C O) s =
      s*(1-r*(sizeMean C*mean B))/(s-r+r*G C (lst B s)) *
      ((1-G C (lst B s))/(sizeMean C*(1-lst B s))) := by
  let := VacationBacklog.probability C hc hg
  let : IsProbabilityMeasure (priorServices B C) := by unfold priorServices; infer_instance
  have m := compound_mean B C hi hc
  have hp := VacationBacklog.pgf C hc hg (lst_mem B hs.le)
  have hp' : G (VacationBacklog.extra C) (lst B s) = (1-G C (lst B s))/(sizeMean C*(1-lst B s)) := by
    apply (eq_div_iff (mul_pos hg (sub_pos.mpr (lst_lt_one B hs hm))).ne').mpr
    change _ = _ at hp
    simpa [G,sizeMean,mul_comm,mul_left_comm,mul_assoc] using hp
  have st : r * mean (batchService B C) < 1 := by rwa [show mean (batchService B C) = _ from m.2]
  rw [customerWait,conv_lst,StationaryWorkload.transform _ _ h hr hs m.1 st,
    show mean (batchService B C) = _ from m.2, batchService,compound_lst B C hs.le,
    priorServices,compound_lst _ _ hs.le]
  change _ * G (VacationBacklog.extra C) (lst B s) = _
  rw [hp']; rfl

theorem customer_mean (h : Stationary O (batchService B C) r) (hr : 0≤r)
    (hi : Integrable (fun b : ℝ≥0 => (b:ℝ)) B) (h₂ : Integrable (fun b : ℝ≥0 => (b:ℝ)^2) B)
    (hc : Integrable (fun n : ℕ => (n:ℝ)) C) (hc₂ : Integrable (fun n : ℕ => (n:ℝ)^2) C)
    (hg : 0<sizeMean C) (stable : r*(sizeMean C*mean B)<1) :
    Integrable (fun w : ℝ≥0 => (w:ℝ)) (customerWait B C O) ∧
    mean (customerWait B C O) =
      r*(sizeMean C*second B+(sizeSecond C-sizeMean C)*(mean B)^2)/(2*(1-r*(sizeMean C*mean B)))+
      ((sizeSecond C-sizeMean C)/(2*sizeMean C))*mean B := by
  let := VacationBacklog.probability C hc hg
  let : IsProbabilityMeasure (priorServices B C) := by unfold priorServices; infer_instance
  have e := VacationBacklog.mean_extra C hc hg hc₂
  have a := compound_mean B C hi hc
  have b := compound_second B C h₂ hc hc₂
  have st : r * mean (batchService B C) < 1 := by rwa [show mean (batchService B C) = _ from a.2]
  have c := compound_mean B _ hi e.1
  have ho := workload_integrable O _ h hr a.1 b.1 st
  have ho' := pk_mean O _ h hr a.1 b.1 st
  have hw := conv_mean O (priorServices B C) ho c.1
  refine ⟨hw.1,hw.2.trans ?_⟩
  change mean O+mean (sums B ∘ₘ VacationBacklog.extra C) = _
  rw [ho',c.2,e.2,show mean (batchService B C) = _ from a.2]
  change r*second (sums B ∘ₘ C)/_+_ = _
  rw [b.2]
  rfl

end LeanQueueingTheory.Queue.BatchWaiting

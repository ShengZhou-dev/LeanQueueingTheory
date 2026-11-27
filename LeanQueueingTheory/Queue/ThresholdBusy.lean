import LeanQueueingTheory.Queue.ThresholdWaiting
import LeanQueueingTheory.Queue.VacationDecomposition
import LeanQueueingTheory.ContinuousTime.ResidualMoment

/-! # Conditional waiting in a busy interval started by N customers

On the clock that runs only while the server is busy, a return to zero
injects the sum of N fresh service requirements. The additional waiting
law at a busy observation is the *residual* of that initial sum.
-/
namespace LeanQueueingTheory.Queue.ThresholdPolicy
open MeasureTheory ProbabilityTheory StationaryWorkload VacationWorkload BatchDurations
open Probability.RandomCountSum ContinuousTime
open scoped NNReal
variable (B : Measure ℝ≥0) [IsProbabilityMeasure B] (N : ℕ)

theorem residual_service_mean (V : Measure ℝ≥0) [IsProbabilityMeasure V]
    (hv : Integrable (fun b : ℝ≥0 => (b:ℝ)) V) (hm : 0<mean V)
    (h₂ : Integrable (fun b : ℝ≥0 => (b:ℝ)^2) V) :
    Integrable id (residual V) ∧ (∫ x, x ∂residual V) = second V/(2*mean V) := by
  have he : (∫ x, x ∂onReal V) = mean V := by
    rw [onReal,integral_map (by fun_prop) (by fun_prop)]; rfl
  have h := EquilibriumInterval.residual_mean (onReal V) (supported V)
    ((integrable_map_measure (by fun_prop) (by fun_prop)).mpr hv) (he ▸ hm)
    ((integrable_map_measure (by fun_prop) (by fun_prop)).mpr h₂)
  rw [he] at h
  have eq : (∫ x : ℝ, x^2 ∂onReal V) = second V := by
    rw [onReal,integral_map (by fun_prop) (by fun_prop)]; rfl
  rwa [eq] at h

theorem busy_increment (hN : 0<N) (hi : Integrable (fun b : ℝ≥0 => (b:ℝ)) B)
    (hm : 0<mean B) (h₂ : Integrable (fun b : ℝ≥0 => (b:ℝ)^2) B) :
    Integrable id (residual (sums B N)) ∧
    (∫ x, x ∂residual (sums B N)) = second B/(2*mean B) + ((N:ℝ)-1)*mean B/2 := by
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have h := fixed_mean B N hi
  have j := fixed_second B N h₂
  have e := residual_service_mean (sums B N) h.1 (h.2 ▸ mul_pos hn hm) j.1
  rw [h.2,j.2] at e
  refine ⟨e.1,e.2.trans ?_⟩
  field_simp [hn.ne',hm.ne']

/-- A deterministic unit service and threshold one already refute the
printed zero busy-conditional increment in (6.7.69). -/
theorem unit_service_counterexample :
    (∫ x, x ∂residual (sums (Measure.dirac 1) 1)) = 1/2 := by
  have h := (busy_increment (Measure.dirac 1) 1 (by decide) (integrable_dirac (by simp))
    (by simp [mean]) (integrable_dirac (by simp))).2
  simpa [second,mean] using h

variable (W O : Measure ℝ≥0) [IsProbabilityMeasure W] [IsProbabilityMeasure O] {r ν : ℝ}

theorem busy_transform (hN : 0<N) (busy : VacationWorkload.Stationary W B (sums B N) r ν)
    (ordinary : StationaryWorkload.Stationary O B r)
    (hi : Integrable (fun b : ℝ≥0 => (b:ℝ)) B) (hm : 0<mean B)
    (stable : r*mean B<1) {s : ℝ} (hs : 0<s) :
    lst W s = lst O s * ((1-(lst B s)^N)/(s*(N*mean B))) := by
  have h := fixed_mean B N hi
  have e := decomposition W B _ busy O ordinary hs hi h.1 (h.2 ▸ mul_pos (Nat.cast_pos.mpr hN) hm) stable
  rwa [fixed_lst,h.2] at e

theorem busy_mean (hN : 0<N) (busy : VacationWorkload.Stationary W B (sums B N) r ν)
    (ordinary : StationaryWorkload.Stationary O B r) (hr : 0≤r)
    (hi : Integrable (fun b : ℝ≥0 => (b:ℝ)) B) (hm : 0<mean B)
    (h₂ : Integrable (fun b : ℝ≥0 => (b:ℝ)^2) B) (stable : r*mean B<1) :
    Integrable (fun w : ℝ≥0 => (w:ℝ)) W ∧ mean W =
      mean O + second B/(2*mean B)+((N:ℝ)-1)*mean B/2 := by
  have h := fixed_mean B N hi
  have pos := h.2 ▸ mul_pos (Nat.cast_pos.mpr hN) hm
  let := residual_probability (sums B N) h.1 pos
  have law := (independent_sum W B _ O busy ordinary hi h.1 pos stable).1
  have ho := workload_integrable O B ordinary hr hi h₂ stable
  have he := busy_increment B N hN hi hm h₂
  have H : Integrable (fun z : ℝ≥0 × ℝ => (z.1:ℝ)+z.2) (O.prod (residual (sums B N))) :=
    (ho.comp_fst _).add (he.1.comp_snd _)
  have hW : Integrable id (onReal W) := (law.identDistrib HasLaw.id).integrable_iff.mp H
  refine ⟨(integrable_map_measure (g := id) (f := ((↑) : ℝ≥0 → ℝ)) (by fun_prop) (by fun_prop)).mp hW,?_⟩
  have e := law.integral_eq
  have hi₂ : Integrable (fun z : ℝ≥0 × ℝ => z.2) (O.prod (residual (sums B N))) := he.1.comp_snd _
  rw [integral_add (ho.comp_fst _) hi₂,integral_fun_fst,integral_fun_snd (fun x : ℝ => x)] at e
  rw [onReal,integral_map (by fun_prop) (by fun_prop)] at e
  simpa [mean,add_assoc,he.2] using e.symm

/-- The extra mean in (6.7.71) holds after the two observation periods
are mixed, including the residual-service contribution of (6.7.69). -/
theorem total_mean (hN : 0<N) (busy : VacationWorkload.Stationary W B (sums B N) r ν)
    (ordinary : StationaryWorkload.Stationary O B r) (hr : 0<r)
    (hi : Integrable (fun b : ℝ≥0 => (b:ℝ)) B) (hm : 0<mean B)
    (h₂ : Integrable (fun b : ℝ≥0 => (b:ℝ)^2) B) (stable : r*mean B<1) :
    (r*mean B)*mean W+(1-r*mean B)*mean (sleeping (exponentialGap r) B N) =
      mean O+((N:ℝ)-1)/(2*r) := by
  let := isProbabilityMeasure_expMeasure hr
  let : IsProbabilityMeasure (exponentialGap r) := Measure.isProbabilityMeasure_map (by fun_prop)
  rw [(busy_mean B N W O hN busy ordinary hr.le hi hm h₂ stable).2,
    (sleeping_mean (exponentialGap r) B N hN (exponential_gap_mean hr).1 hi).2,(exponential_gap_mean hr).2,
    pk_mean O B ordinary hr.le hi h₂ stable]
  unfold second
  field_simp [hr.ne',hm.ne',(sub_pos.mpr stable).ne']
  ring

end LeanQueueingTheory.Queue.ThresholdPolicy

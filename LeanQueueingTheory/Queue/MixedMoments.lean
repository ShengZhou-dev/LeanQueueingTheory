import LeanQueueingTheory.Queue.MixedBoundary
import LeanQueueingTheory.Queue.VacationPopulation

/-! # Population moments from the mixed-queue generating function -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open Markov MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
variable {s : ℕ} (P : Pool s)

/-- Existence of every stationary population moment, using the tail bound proved
from the primitive rates and uniqueness of the stationary law. -/
theorem moments (π : Measure (Population s)) [IsProbabilityMeasure π] (inv : P.events.kernel.Invariant π) (d : ℕ) :
    Integrable (fun x : Population s => (x.1:ℝ)^d) π := by
  have time : ∀ t,(Uniformization.transition P.events.kernel P.events.speed t).Invariant π := fun _ => Uniformization.invariant _ inv _
  obtain ⟨ν,A,B,M,ha,hb,hν,_,hT,bound⟩ := P.stable_stationary (P.stationary_iff.mp ⟨π,inferInstance,time⟩)
  rw [P.unique ν π (hT 1) (time 1)] at bound
  have hA : ‖(A:ℝ)⁻¹‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr A.coe_nonneg)]; exact (inv_lt_one₀ (show (0:ℝ)<A from zero_lt_one.trans ha)).mpr ha
  let b := fun j : Fin (s+1) => (M:ℝ)*(B:ℝ)⁻¹^j.val
  have sum := (summable_pow_mul_geometric_of_norm_lt_one d hA).mul_of_nonneg ((hasSum_fintype b).summable)
    (fun _ => by positivity) (fun j => by dsimp [b]; positivity)
  rw [←Measure.sum_smul_dirac π]
  apply (integrable_sum_dirac_iff (fun x => measure_ne_top π {x})).mpr
  apply sum.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
  intro x; rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  calc
    _ ≤ (M:ℝ)/(weight A B x:ℝ)*(x.1:ℝ)^d := mul_le_mul_of_nonneg_right (bound x) (by positivity)
    _ = _ := by dsimp [b,weight]; simp only [div_eq_mul_inv,mul_inv,inv_pow]; ring

/-- The left derivative at one is the first-class population moment restricted to
phase j. The expression remains defined at a zero derivative of a diagonal polynomial. -/
theorem pgf_left_derivative (π : Measure (Population s)) [IsProbabilityMeasure π] (inv : P.events.kernel.Invariant π) (j : ℕ) :
    Tendsto (fun z => (pgf π j 1-pgf π j z)/(1-z)) (𝓝[<] 1)
      (𝓝 (∫ x : Population s,if x.2.val=j then (x.1:ℝ) else 0 ∂π)) := by
  let N (x : Population s) := if x.2.val=j then x.1 else 0
  have hN : Measurable N := .of_discrete
  let C := π.map N
  let : IsProbabilityMeasure C := Measure.isProbabilityMeasure_map hN.aemeasurable
  have total : Integrable (fun x : Population s => (x.1:ℝ)) π := by simpa using P.moments π inv 1
  have hi : Integrable (fun n : ℕ => (n:ℝ)) C := by
    apply (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hN.aemeasurable).mpr
    apply total.mono' Measurable.of_discrete.aestronglyMeasurable (.of_forall (fun x => ?_))
    change ‖(N x:ℝ)‖≤x.1; rw [Real.norm_natCast]; by_cases e : x.2.val=j <;> simp [N,e]
  have lim := VacationEmbedded.mean_slope C hi
  have mean : (∫ n : ℕ,(n:ℝ) ∂C)=(∫ x : Population s,if x.2.val=j then (x.1:ℝ) else 0 ∂π) := by
    rw [show C=π.map N from rfl,integral_map hN.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    apply integral_congr_ae; exact .of_forall (fun x => by by_cases e : x.2.val=j <;> simp [N,e])
  rw [mean] at lim
  apply lim.congr'; filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1)),self_mem_nhdsWithin (s := Iio (1:ℝ))] with z lo hi
  change 0<z at lo; change z<1 at hi
  let f (x : Population s) := z^(N x)
  have ifn : Integrable f π := Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg lo.le _)]; exact pow_le_one₀ lo.le hi.le)
  have sl (w : ℝ) (hw : w∈Icc 0 1) : Integrable (slice j w (s := s)) π :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun x => by
      by_cases e : x.2.val=j <;> simp [slice,e,abs_of_nonneg hw.1,pow_le_one₀ hw.1 hw.2])
  have eq (x : Population s) : 1-f x=slice j 1 x-slice j z x := by by_cases e : x.2.val=j <;> simp [slice,f,N,e]
  have h := congrArg (fun g : Population s → ℝ => ∫ x,g x ∂π) (funext eq)
  rw [integral_sub (integrable_const _) ifn,integral_const,integral_sub (sl _ ⟨zero_le_one,le_rfl⟩) (sl _ ⟨lo.le,hi.le⟩)] at h
  rw [VacationEmbedded.G,show C=π.map N from rfl,integral_map hN.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simpa [pgf,f] using congrArg (· /(1-z)) h

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool

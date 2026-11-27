import LeanQueueingTheory.Queue.MixedElimination

/-! # The derivative formula (4.3.16) at a zero diagonal derivative -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open Markov MeasureTheory ProbabilityTheory Set

/-- One server, both arrival rates one, delay service rate two and loss service rate one. -/
noncomputable def derivativeExample : Pool 1 := ⟨1,1,2,1,by decide,by norm_num,by norm_num⟩

private theorem one_boundary : boundaryStates 1 = {((0,0):Population 1)} := by decide +kernel

private theorem example_pgf (π : Measure (Population 1)) [IsProbabilityMeasure π]
    (inv : derivativeExample.events.kernel.Invariant π) {z : ℝ} (hz : z∈Ioc 0 1) :
    pgf π 1 z=π.real {(0,0)}/(2-z) := by
  have h := derivativeExample.pgf_equation π inv 1 ⟨hz.1.le,hz.2⟩
  have last := pgf_end π z
  rw [show 1+1=2 by decide] at last h
  rw [last,mul_zero,zero_add,boundary,one_boundary,Finset.sum_singleton] at h
  simp [diagonal,correction,derivativeExample,slice] at h
  apply (eq_div_iff (by linarith only [hz.2] : 2-z≠0)).mpr
  apply mul_left_cancel₀ hz.1.ne'
  linear_combination h

/-- The phase-one derivative is strictly positive even though the printed denominator
contains the vanishing derivative of the phase-one diagonal. -/
theorem derivative_counterexample : ∃ π : Measure (Population 1), IsProbabilityMeasure π ∧
    derivativeExample.events.kernel.Invariant π ∧ 0<π.real {(0,0)} ∧
    HasDerivWithinAt (pgf π 1) (π.real {(0,0)}) (Ioc 0 1) 1 ∧
    HasDerivAt (derivativeExample.diagonal 1) 0 1 := by
  obtain ⟨π,hπ,stat⟩ := derivativeExample.stationary_iff.mpr (by norm_num [derivativeExample])
  have inv := (Uniformization.invariant_iff _ derivativeExample.events.positive π).mp stat
  refine ⟨π,hπ,inv,ENNReal.toReal_pos (derivativeExample.empty_pos π (stat 1)).ne' (measure_ne_top _ _),?_,?_⟩
  · have h := (hasDerivAt_const (1:ℝ) (π.real {((0,0):Population 1)})).div
      ((hasDerivAt_id (1:ℝ)).const_sub 2) (by norm_num)
    have der : HasDerivAt (fun z : ℝ => π.real {((0,0):Population 1)}/(2-z)) (π.real {(0,0)}) 1 := by
      convert! h using 1; norm_num
    exact der.hasDerivWithinAt.congr_of_mem (fun _ hz => example_pgf π inv hz) (by norm_num)
  · have h := ((hasDerivAt_id (1:ℝ)).mul ((hasDerivAt_id (1:ℝ)).const_sub 1)).add (hasDerivAt_id (1:ℝ))
    convert! h using 1
    · funext z; simp [diagonal,derivativeExample]
    · norm_num

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool

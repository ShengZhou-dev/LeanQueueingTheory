import LeanQueueingTheory.Markov.StationaryIncrements
import LeanQueueingTheory.Markov.PhaseCorrector
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Exponential tests for finitely many homogeneous jump mechanisms -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath
open Filter Set Real
open scoped Topology
variable {I L : Type*} [Fintype I] [Nonempty I] [Fintype L]

/-- A negative phase-corrected drift gives one positive tilt and a
strict exponential contraction simultaneously in every phase. -/
theorem common_tilt (a b : I → L → ℝ) (neg : ∀ i,∑ l,a i l*b i l<0) :
    ∃ θ ε : ℝ,0<θ ∧ 0<ε ∧ ∀ i, (∑ l,a i l*(exp (θ*b i l)-1))≤ -ε := by
  let f (i : I) (z : ℝ):=∑ l,a i l*(exp (z*b i l)-1)
  have deriv (i : I) : HasDerivAt (f i) (∑ l,a i l*b i l) 0 := by
    apply HasDerivAt.fun_sum
    intro l _
    have e:=((((hasDerivAt_id (0:ℝ)).mul_const (b i l)).exp).sub_const 1).const_mul (a i l)
    simpa only [id_eq,zero_mul,exp_zero,one_mul] using e
  have ev (i : I) : ∀ᶠ z in 𝓝[>] (0:ℝ),f i z<0 := by
    have e:=((deriv i).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually (gt_mem_nhds (neg i))
    filter_upwards [e,self_mem_nhdsWithin] with z hz pos
    have zero : f i 0=0 := by simp [f]
    rw [slope_def_field,zero,sub_zero,sub_zero] at hz
    exact lt_of_not_ge (fun h => hz.not_ge (div_nonneg h pos.le))
  have positive : ∀ᶠ z in 𝓝[>] (0:ℝ),0<z := self_mem_nhdsWithin
  obtain ⟨θ,pos,hθ⟩:=(positive.and (Filter.eventually_all.mpr ev)).exists
  obtain ⟨i,_,hi⟩:=Finset.exists_max_image Finset.univ (fun j => f j θ) Finset.univ_nonempty
  refine ⟨θ,-f i θ,pos,neg_pos.mpr (hθ i),fun k => ?_⟩
  simpa only [neg_neg] using hi k (Finset.mem_univ _)

end LeanQueueingTheory.Markov.QuasiBirthDeath

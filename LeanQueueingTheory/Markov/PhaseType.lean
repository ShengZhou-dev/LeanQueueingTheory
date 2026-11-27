import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Probability.Kernel.Basic
import Mathlib.Tactic

/-! # Absorption in a finite continuous-time phase process
B(t) is the transient-to-transient block. The Markov composition law, right
derivative at the origin and continuity characterize its entire evolution.
Absorption is identified from a process whose nonabsorbed phases form this block.
-/
namespace LeanQueueingTheory.Markov.PhaseType
open MeasureTheory ProbabilityTheory Set NormedSpace Matrix
open scoped Matrix.Norms.Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

structure TransientBlock (I : Type*) [Fintype I] [DecidableEq I] where
  B : ℝ → Matrix I I ℝ
  G : Matrix I I ℝ
  initial : B 0 = 1
  compose : ∀ s t, 0 ≤ s → 0 ≤ t → B (s+t) = B s * B t
  continuous : ContinuousOn B (Ici 0)
  generator : HasDerivWithinAt B G (Ici 0) 0

namespace TransientBlock
variable (M : TransientBlock I)

set_option backward.isDefEq.respectTransparency false in
theorem forward {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt M.B (M.B t * M.G) (Ici t) t := by
  have inner : HasDerivWithinAt (fun u : ℝ => u-t) 1 (Ici t) t :=
    ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
  have hshift := M.generator.scomp_of_eq t inner (fun u (hu : t ≤ u) => sub_nonneg.mpr hu) (by simp)
  have hprod := hshift.const_mul (M.B t)
  apply (show HasDerivWithinAt (fun u => M.B t * M.B (u-t)) (M.B t*M.G) (Ici t) t by simpa using hprod).congr_of_mem _ self_mem_Ici
  intro u hu
  simpa using M.compose t (u-t) ht (sub_nonneg.mpr hu)

set_option backward.isDefEq.respectTransparency false in
theorem exponential {t : ℝ} (ht : 0 ≤ t) : M.B t = exp (t • M.G) := by
  let C := fun u : ℝ => exp (u • (-M.G))
  have dC (u : ℝ) : HasDerivAt C ((-M.G)*C u) u := hasDerivAt_exp_smul_const' (-M.G) u
  let V := fun u => M.B u * C u
  have hc : ContinuousOn V (Icc 0 t) :=
    (M.continuous.mono Icc_subset_Ici_self).mul (fun x _ => (dC x).continuousAt.continuousWithinAt)
  have hv (u : ℝ) (hu : u ∈ Ico 0 t) : HasDerivWithinAt V 0 (Ici u) u := by
    have hh := (M.forward hu.1).fun_mul ((dC u).hasDerivWithinAt (s := Ici u))
    simpa only [neg_mul,mul_neg,mul_assoc,add_neg_cancel,neg_add_cancel] using hh
  have hh := constant_of_has_deriv_right_zero hc hv t (right_mem_Icc.mpr ht)
  change M.B t * C t = M.B 0 * C 0 at hh
  simp only [C, M.initial, zero_smul,one_mul,smul_neg] at hh
  have hcancel : exp (-(t • M.G)) * exp (t • M.G) = 1 := by
    rw [←Matrix.exp_add_of_commute _ _ (Commute.refl _).neg_left,neg_add_cancel,exp_zero]
  have he := congrArg (· * exp (t • M.G)) hh
  simpa only [mul_assoc,hcancel,mul_one,neg_zero,exp_zero,one_mul] using he

/-- On the event τ≤t the process has reached its absorbing state. Before then,
the transient-state probabilities are given by the initial distribution times
the transient transition block. -/
theorem absorption_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → ℝ) (Y : ℝ → Ω → Option I) (α : I → ℝ)
    (hY : ∀ t (i : Option I), MeasurableSet (Y t ⁻¹' {i})) (hτ : ∀ t ω, 0 ≤ t → (τ ω ≤ t ↔ Y t ω = none))
    (hm : ∀ t j, 0 ≤ t → P.real (Y t ⁻¹' {some j}) = ∑ i, α i*M.B t i j)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | τ ω ≤ t} = 1 - ∑ j, ∑ i, α i * exp (t • M.G) i j := by
  classical
  have hmass : (∑ z : Option I, P.real (Y t ⁻¹' {z})) = 1 := by
    have hh := sum_measure_preimage_singleton (μ := P) (Finset.univ : Finset (Option I)) (fun i _ => hY t i)
    rw [Finset.coe_univ,preimage_univ,measure_univ] at hh
    have hh' := congrArg ENNReal.toReal hh
    rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),ENNReal.toReal_one] at hh'
    exact hh'
  rw [Fintype.sum_option] at hmass
  have he : {ω | τ ω ≤ t} = Y t ⁻¹' {none} := Set.ext fun ω => hτ t ω ht
  rw [he]
  simp_rw [hm t _ ht, M.exponential ht] at hmass
  linarith

end TransientBlock
end LeanQueueingTheory.Markov.PhaseType

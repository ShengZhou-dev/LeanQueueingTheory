import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Finite stochastic semigroups and the Kolmogorov equations -/
namespace LeanQueueingTheory.Markov
open Set Matrix

/-- Values at negative times are unused. All derivatives are taken from the right. -/
structure FiniteSemigroup (E : Type*) [Fintype E] [DecidableEq E] where
  transition : ℝ → Matrix E E ℝ
  generator : Matrix E E ℝ
  identity : transition 0 = 1
  stochastic : ∀ t, 0 ≤ t → transition t ∈ rowStochastic ℝ E
  compose : ∀ s t, 0 ≤ s → 0 ≤ t → transition (s+t) = transition s * transition t
  infinitesimal : ∀ i j, HasDerivWithinAt (fun u => transition u i j) (generator i j) (Ici 0) 0

namespace FiniteSemigroup
variable {E : Type*} [Fintype E] [DecidableEq E] (M : FiniteSemigroup E)

private theorem shift (t : ℝ) (i j : E) :
    HasDerivWithinAt (fun u => M.transition (u-t) i j) (M.generator i j) (Ici t) t := by
  have hg : HasDerivWithinAt (fun u : ℝ => u-t) 1 (Ici t) t :=
    ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
  simpa [Function.comp_def] using (M.infinitesimal i j).comp_of_eq t hg
    (fun x (hx : t ≤ x) => (show 0 ≤ x - t from sub_nonneg.mpr hx)) (by simp)

theorem forward {t : ℝ} (ht : 0 ≤ t) (i j : E) :
    HasDerivWithinAt (fun u => M.transition u i j) ((M.transition t * M.generator) i j) (Ici t) t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun k _ => (M.shift t k j).const_mul (M.transition t i k))
  apply h.congr_of_mem _ self_mem_Ici
  intro x hx
  simpa [Matrix.mul_apply] using congrArg (fun m : Matrix E E ℝ => m i j)
    (M.compose t (x-t) ht (sub_nonneg.mpr hx))

theorem backward {t : ℝ} (ht : 0 ≤ t) (i j : E) :
    HasDerivWithinAt (fun u => M.transition u i j) ((M.generator * M.transition t) i j) (Ici t) t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun k _ => (M.shift t i k).mul_const (M.transition t k j))
  apply h.congr_of_mem _ self_mem_Ici
  intro x hx
  simpa [Matrix.mul_apply] using congrArg (fun m : Matrix E E ℝ => m i j)
    (M.compose (x-t) t (sub_nonneg.mpr hx) ht)

theorem commute_generator {t : ℝ} (ht : 0 ≤ t) :
    M.transition t * M.generator = M.generator * M.transition t := by
  ext i j
  exact ((M.forward ht i j).derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
    ((M.backward ht i j).derivWithin (uniqueDiffWithinAt_Ici t))

theorem generator_row_sum (i : E) : ∑ j, M.generator i j = 0 := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ => M.infinitesimal i j)
  have hconst : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) (∑ j, M.generator i j) (Ici 0) 0 := by
    apply h.congr_of_mem _ self_mem_Ici
    intro t ht
    exact (sum_row_of_mem_rowStochastic (M.stochastic t ht) i).symm
  exact (hconst.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    ((hasDerivWithinAt_const 0 (Ici 0) (1 : ℝ)).derivWithin (uniqueDiffWithinAt_Ici 0))

end FiniteSemigroup
end LeanQueueingTheory.Markov

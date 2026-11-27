import LeanQueueingTheory.Network.ResetBalance
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Random signal marks and their local traffic coefficients -/
namespace LeanQueueingTheory.Network.Signals
open MeasureTheory ProbabilityTheory Set NegativeCustomers
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (q : I → MM1.Rates)

noncomputable def actionMean (K : Kernel (I → ℕ) (I → ℕ)) (f : (I → ℕ) → ℝ) (n : I → ℕ) :=
  ∫ m, f m ∂K n

def Represents (K : Kernel (I → ℕ) (I → ℕ)) (c : I → ℝ) : Prop :=
  ∀ f : (I → ℕ) → ℝ, (∀ n, ‖f n‖ ≤ 1) →
  (∫ n, actionMean K f n ∂law q) - (∫ n, f n ∂law q) = ∑ i, c i * delta q i f

theorem bound_mean {E : Type*} [MeasurableSpace E] (M : Measure E) [IsProbabilityMeasure M]
    (f : E → ℝ) (hf : Measurable f) (bound : ∀ n, ‖f n‖ ≤ 1) : ‖∫ n, f n ∂M‖ ≤ 1 := by
  have hi : Integrable f M := Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ bound)
  calc
    _ ≤ ∫ n, ‖f n‖ ∂M := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : E, (1:ℝ) ∂M := integral_mono hi.norm (integrable_const _) bound
    _ = _ := by simp

omit [DecidableEq I] in
theorem randomized_effect {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (p : PMF J) (a : (I → ℕ) → J → I → ℕ) (f : (I → ℕ) → ℝ) (bound : ∀ n, ‖f n‖ ≤ 1) :
    (∫ n, actionMean (markKernel p a) f n ∂law q) -(∫ n, f n ∂law q) =
      ∫ j, ((∫ n, f (a n j) ∂law q)-(∫ n, f n ∂law q)) ∂p.toMeasure := by
  have row (n) : actionMean (markKernel p a) f n = ∫ j, f (a n j) ∂p.toMeasure := by
    rw [actionMean,markKernel,Kernel.coe_mk,←PMF.toMeasure_map _ _ Measurable.of_discrete,
      integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have hb : Integrable (fun z : (I → ℕ) × J => f (a z.1 z.2)) ((law q).prod p.toMeasure) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun _ => bound _)
  have hi : Integrable (fun j => ∫ n, f (a n j) ∂law q) p.toMeasure := Integrable.of_bound
    Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun _ =>
      bound_mean (law q) _ Measurable.of_discrete (fun _ => bound _))
  simp_rw [row]
  rw [integral_integral_swap hb,integral_sub hi (integrable_const _)]
  simp

noncomputable def basis (i : I) (v : ℝ) (j : I) := if i=j then v else 0

theorem at_basis (i : I) (v : ℝ) (f : (I → ℕ) → ℝ) :
    ∑ j, basis i v j * delta q j f = v*delta q i f := by simp [basis,ite_mul]

theorem random_removal (i : I) (sizes : PMF ℕ) :
    Represents q (removal i sizes) (basis i (-(∫ k, removalFactor (q i).rho k ∂sizes.toMeasure))) := by
  intro f bound
  rw [at_basis,removal,randomized_effect q _ _ f bound]
  simp_rw [show ∀ k, ((∫ n, f (applyAction n (.remove i k)) ∂law q)-(∫ n, f n ∂law q)) =
      -removalFactor (q i).rho k*delta q i f from fun k => remove_many_balance q i k f bound]
  rw [integral_mul_const,integral_neg]

theorem random_trigger [MeasurableSpace I] [MeasurableSingletonClass I] (i : I) (route : PMF I) :
    Represents q (triggering i route)
      (fun j => (q i).rho*(route j).toReal - basis i (q i).rho j) := by
  intro f bound
  rw [triggering,randomized_effect q _ _ f bound]
  simp_rw [trigger_balance q i _ f bound]
  rw [integral_const_mul,integral_sub Integrable.of_finite (integrable_const _),
    PMF.integral_eq_sum,integral_const,probReal_univ,one_smul]
  simp only [sub_mul,Finset.sum_sub_distrib,at_basis,smul_eq_mul,←Finset.mul_sum,mul_sub,mul_assoc]

theorem random_reset (i : I) :
    Represents q (resetting i (MM1.distribution (q i)).toPMF) (basis i (q i).rho) := by
  intro f bound
  rw [at_basis,resetting,randomized_effect q _ _ f bound,Measure.toPMF_toMeasure]
  have bi : Integrable (fun z : (I → ℕ) × ℕ => f (applyAction z.1 (.reset i z.2)))
      ((law q).prod (MM1.distribution (q i))) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun _ => bound _)
  have hi : Integrable (fun k => ∫ n, f (applyAction n (.reset i k)) ∂law q) (MM1.distribution (q i)) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun k =>
      bound_mean (law q) _ Measurable.of_discrete (fun _ => bound _))
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,
    ←integral_prod_symm _ bi]
  exact reset_balance q i f bound

end LeanQueueingTheory.Network.Signals

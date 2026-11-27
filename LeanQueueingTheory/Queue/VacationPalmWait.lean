import LeanQueueingTheory.Queue.VacationObservation

/-! # Arrival-epoch laws of the first and of an arbitrary admitted customer -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory ProbabilityTheory Matrix Set Markov ConservativeGenerator BatchAdmission Stage
open scoped ENNReal NNReal MeasureTheory
set_option backward.isDefEq.respectTransparency false

inductive Sampling | first | customer deriving DecidableEq

def labels : Sampling → ℕ → ℕ
  | .first, count => min 1 count
  | .customer, count => count

theorem first_label (count : ℕ) : labels .first count=if count=0 then 0 else 1 := by
  change min 1 count=_; split <;> omega

noncomputable def waitingLabels (D : Periods) (tag : Sampling) (m : Stage) (n count : ℕ)
    (R : Measure ℝ≥0) := ∑ l ∈ Finset.range (labels tag count), waitFrom D m n l R

theorem label_transform (D : Periods) (tag : Sampling) (m : Stage) (n count : ℕ) (R : Measure ℝ≥0)
    [IsFiniteMeasure R] {θ : ℝ} (hθ : 0≤θ) :
    laplace (waitingLabels D tag m n count R) θ=
      laplace R θ*(if needsSetup m then ENNReal.ofReal (durationTransform D.setup θ) else 1)*
      ENNReal.ofReal (durationTransform D.service θ)^(ahead m n)*
      positions (ENNReal.ofReal (durationTransform D.service θ)) (labels tag count) := by
  rw [waitingLabels,laplace,lintegral_finsetSum_measure]
  change (∑ l ∈ Finset.range _,laplace (waitFrom D m n l R) θ)=_
  simp only [wait_from_transform _ _ _ _ _ hθ,pow_add,positions,Finset.mul_sum,mul_assoc]

variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ}
variable (A : Input I K) (p : Policy) (D : Periods) (w : State K I → ℝ)

/-- An unnormalized waiting-time measure per embedded step. Keep the post-arrival
phase b in the mark. The BMAP intensity is evaluated at the observed pre-arrival phase. -/
noncomputable def waitingRate (tag : Sampling) (b : I) : Measure ℝ≥0 :=
  ∑ x : State K I,∑ j : Level K, ENNReal.ofReal (A.batch j x.2 b) •
    waitingLabels D tag x.1.1 x.1.2.val (admitted p x.1.2 (j.val+1)) (atLevel A p D w x.1.1 x.1.2 x.2)

theorem waiting_transform (tag : Sampling) (b : I) {θ : ℝ} (hθ : 0≤θ) :
    laplace (waitingRate A p D w tag b) θ=
      ∑ x : State K I, ∑ j : Level K, ENNReal.ofReal (A.batch j x.2 b)*
        (laplace (atLevel A p D w x.1.1 x.1.2 x.2) θ*
         (if needsSetup x.1.1 then ENNReal.ofReal (durationTransform D.setup θ) else 1)*
         ENNReal.ofReal (durationTransform D.service θ)^(ahead x.1.1 x.1.2.val)*
         positions (ENNReal.ofReal (durationTransform D.service θ)) (labels tag (admitted p x.1.2 (j.val+1)))) := by
  simp only [waitingRate,laplace_sum,laplace_smul,label_transform _ _ _ _ _ _ hθ]

theorem accepted_flux (tag : Sampling) (b : I) :
    waitingRate A p D w tag b univ=
      ∑ x : State K I,∑ j : Level K, ENNReal.ofReal (A.batch j x.2 b)*
        (atLevel A p D w x.1.1 x.1.2 x.2 univ*labels tag (admitted p x.1.2 (j.val+1))) := by
  rw [←laplace_zero,waiting_transform A p D w tag b le_rfl]
  simp [durationTransform,laplace_zero,positions_one]

instance (tag : Sampling) (b : I) : IsFiniteMeasure (waitingRate A p D w tag b) := by
  constructor; rw [accepted_flux]
  apply ENNReal.sum_lt_top.mpr; intro x _
  apply ENNReal.sum_lt_top.mpr; intro j _
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (measure_lt_top _ _) (by simp))

noncomputable def waitLaw (tag : Sampling) : Measure ℝ≥0 :=
  let ν:=∑ b,waitingRate A p D w tag b
  (ν univ)⁻¹ • ν

theorem admitted_wait (tag : Sampling) (pos : (∑ b,waitingRate A p D w tag b) univ≠0) :
    IsProbabilityMeasure (waitLaw A p D w tag) ∧ ∀ θ,
      laplace (waitLaw A p D w tag) θ =
        (∑ b,laplace (waitingRate A p D w tag b) θ)/(∑ b,waitingRate A p D w tag b) univ := by
  let ν:=∑ b,waitingRate A p D w tag b
  constructor
  · constructor; change ((ν univ)⁻¹ • ν) univ=1
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel pos (measure_ne_top ν univ)]
  · intro θ; rw [waitLaw,laplace_smul,laplace_sum,mul_comm,div_eq_mul_inv]

end LeanQueueingTheory.Queue.VacationBoundary

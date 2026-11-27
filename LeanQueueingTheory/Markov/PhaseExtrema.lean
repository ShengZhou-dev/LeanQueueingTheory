import LeanQueueingTheory.Markov.PhaseType
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Probability.Independence.Basic

/-! # Independent PH clocks and their first absorption (§7.1)

The killed semigroup of the joint transient phases is the tensor product.
The derivative at zero yields the Kronecker sum, including coincident
initial times and components of different orders.
-/
namespace LeanQueueingTheory.Markov.PhaseType.TransientBlock
open MeasureTheory ProbabilityTheory Set Matrix NormedSpace
open scoped Kronecker Matrix.Norms.Operator
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

noncomputable def tensor (A : TransientBlock I) (B : TransientBlock J) : TransientBlock (I × J) where
  B t := A.B t ⊗ₖ B.B t
  G := (A.G ⊗ₖ (1 : Matrix J J ℝ)) + ((1 : Matrix I I ℝ) ⊗ₖ B.G)
  initial := by rw [A.initial,B.initial,one_kronecker_one]
  compose s t hs ht := by rw [A.compose s t hs ht,B.compose s t hs ht,mul_kronecker_mul]
  continuous := by
    apply continuousOn_pi.mpr
    rintro ⟨i,j⟩
    apply continuousOn_pi.mpr
    rintro ⟨k,l⟩
    exact ((continuousOn_pi.mp (continuousOn_pi.mp A.continuous i)) k).mul
      ((continuousOn_pi.mp (continuousOn_pi.mp B.continuous j)) l)
  generator := by
    apply hasDerivWithinAt_pi.mpr
    rintro ⟨i,j⟩
    apply hasDerivWithinAt_pi.mpr
    rintro ⟨k,l⟩
    have h := ((hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp A.generator i)) k).mul
      ((hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp B.generator j)) l)
    simpa only [A.initial,B.initial,Matrix.add_apply,kronecker_apply,mul_comm,Pi.mul_def] using h

noncomputable def survival (a : I → ℝ) (A : TransientBlock I) (t : ℝ) :=
  ∑ i, ∑ j, a i * A.B t i j

theorem tensor_survival (a : I → ℝ) (b : J → ℝ) (A : TransientBlock I) (B : TransientBlock J) (t : ℝ) :
    survival (fun p : I × J => a p.1*b p.2) (tensor A B) t = survival a A t * survival b B t := by
  have prodSum (f : I → ℝ) (g : J → ℝ) :
      (∑ p : I × J, f p.1 * g p.2) = (∑ i, f i)*(∑ j, g j) := by
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  unfold survival
  rw [←prodSum]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  rw [←prodSum]
  apply Finset.sum_congr rfl
  rintro ⟨k,l⟩ _
  change a i * b j * (A.B t i k * B.B t j l) = _
  ring

/-- The actual first absorption of independent clocks has the product survival
law and the joint transient phase generator of (7.1.55–56). -/
theorem minimum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (ind : IndepFun X Y P) (a : I → ℝ) (b : J → ℝ)
    (A : TransientBlock I) (B : TransientBlock J)
    (hX : ∀ t, 0 ≤ t → P.real (X ⁻¹' Ioi t) = survival a A t)
    (hY : ∀ t, 0 ≤ t → P.real (Y ⁻¹' Ioi t) = survival b B t) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < min (X ω) (Y ω)} =
      ∑ i : I × J, ∑ j, a i.1 * b i.2 * exp (t • (tensor A B).G) i j := by
  have he : {ω | t < min (X ω) (Y ω)} = (X ⁻¹' Ioi t) ∩ (Y ⁻¹' Ioi t) := by ext; simp
  have h := congrArg ENNReal.toReal (ind.measure_inter_preimage_eq_mul (Ioi t) (Ioi t)
    (measurableSet_Ioi (a := t)) (measurableSet_Ioi (a := t)))
  rw [he,measureReal_def,h,ENNReal.toReal_mul]
  change P.real (X ⁻¹' Ioi t)*P.real (Y ⁻¹' Ioi t) = _
  rw [hX t ht,hY t ht,←tensor_survival,survival,(tensor A B).exponential ht]

end LeanQueueingTheory.Markov.PhaseType.TransientBlock

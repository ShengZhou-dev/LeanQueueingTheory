import LeanQueueingTheory.Markov.PhaseExtrema
import Mathlib.Data.Matrix.Block

/-! # Last absorption of two independent PH clocks (Theorem 7.10)

The joint process retains states with one live clock. Delete only the
double cemetery from the tensor product of the two full phase chains.
-/
namespace LeanQueueingTheory.Markov.PhaseType.TransientBlock
open MeasureTheory ProbabilityTheory Set Matrix NormedSpace
open scoped Kronecker Matrix.Norms.Operator

/-- Restrict a phase semigroup to the states other than an absorbing point. -/
noncomputable def kill {E : Type*} [Fintype E] [DecidableEq E] (M : TransientBlock E) (d : E)
    (absorbs : ∀ t, 0 ≤ t → ∀ y, y ≠ d → M.B t d y = 0) : TransientBlock {e : E // e ≠ d} where
  B t := (M.B t).toBlock (· ≠ d) (· ≠ d)
  G := M.G.toBlock (· ≠ d) (· ≠ d)
  initial := by ext i j; simp [M.initial,Matrix.toBlock_apply,Matrix.one_apply,Subtype.ext_iff]
  compose s t hs ht := by
    rw [M.compose s t hs ht,toBlock_mul_eq_add _ (· ≠ d)]
    have hz : (M.B t).toBlock (fun i => ¬i ≠ d) (· ≠ d) = 0 := by
      ext i j
      change M.B t i.val j.val = 0
      rw [not_ne_iff.mp i.property]
      exact absorbs t ht j.val j.property
    rw [hz,Matrix.mul_zero,add_zero]
  continuous := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
    continuousOn_pi.mp (continuousOn_pi.mp M.continuous i.val) j.val
  generator := hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr fun j =>
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp M.generator i.val) j.val

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
abbrev Live (I J : Type*) := {x : Option I × Option J // x ≠ (none,none)}

noncomputable def lastBlock (A : TransientBlock (Option I)) (B : TransientBlock (Option J))
    (deadA : ∀ t, 0 ≤ t → ∀ i, A.B t none (some i) = 0)
    (deadB : ∀ t, 0 ≤ t → ∀ j, B.B t none (some j) = 0) : TransientBlock (Live I J) :=
  kill (tensor A B) (none,none) (by
    rintro t ht ⟨_|i,_|j⟩ h
    · exact False.elim (h rfl)
    · change _ * B.B t none (some j) = 0
      rw [deadB t ht j,mul_zero]
    · change A.B t none (some i) * _ = 0
      rw [deadA t ht i,zero_mul]
    · change A.B t none (some i) * _ = 0
      rw [deadA t ht i,zero_mul])

theorem live_card : Fintype.card (Live I J) = Fintype.card I * Fintype.card J +
    Fintype.card I + Fintype.card J := by
  rw [show Fintype.card (Live I J) = Fintype.card (Option I × Option J) - 1 by
    exact Fintype.card_subtype_compl _]
  simp only [Fintype.card_prod,Fintype.card_option]
  rw [Nat.add_mul,Nat.mul_add,one_mul,mul_one]
  omega

private theorem sum_except {E : Type*} [Fintype E] [DecidableEq E] (d : E) (f : E → ℝ) :
    (∑ e : {e : E // e ≠ d}, f e.val) + f d = ∑ e, f e := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun e => e ≠ d) f
  let : Unique {x : E // ¬x ≠ d} :=
    ⟨⟨⟨d,by simp⟩⟩, fun x => Subtype.ext (not_ne_iff.mp x.property)⟩
  have onlyOne : (∑ x : {x : E // ¬x ≠ d}, f x.val) = f d := Fintype.sum_unique _
  rwa [onlyOne] at h

/-- From a specified pair of initial phases, the joint killed row sums to one
minus the probability that both components have already been absorbed. -/
theorem last_survival (A : TransientBlock (Option I)) (B : TransientBlock (Option J))
    (deadA : ∀ t, 0 ≤ t → ∀ i, A.B t none (some i) = 0)
    (deadB : ∀ t, 0 ≤ t → ∀ j, B.B t none (some j) = 0)
    (i : I) (j : J) {t : ℝ} (ht : 0 ≤ t)
    (ha : ∑ x, A.B t (some i) x = 1) (hb : ∑ y, B.B t (some j) y = 1) :
    (∑ z, exp (t • (lastBlock A B deadA deadB).G) (⟨(some i,some j),by simp⟩ : Live I J) z) =
      1 - A.B t (some i) none * B.B t (some j) none := by
  rw [← (lastBlock A B deadA deadB).exponential ht]
  change (∑ z : Live I J, A.B t (some i) z.val.1 * B.B t (some j) z.val.2) = _
  have h := sum_except (none,none) (fun z : Option I × Option J => A.B t (some i) z.1 * B.B t (some j) z.2)
  simp only [Fintype.sum_prod_type,←Finset.mul_sum,hb,mul_one,ha] at h
  linarith

/-- The CDF of the actual maximum equals the CDF of the last-absorption
block with initial weights alpha tensor beta on the jointly live pairs. -/
theorem maximum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (ind : IndepFun X Y P)
    (A : TransientBlock (Option I)) (B : TransientBlock (Option J))
    (deadA : ∀ t, 0 ≤ t → ∀ i, A.B t none (some i) = 0)
    (deadB : ∀ t, 0 ≤ t → ∀ j, B.B t none (some j) = 0)
    (a : I → ℝ) (b : J → ℝ) (na : ∑ i, a i = 1) (nb : ∑ j, b j = 1)
    {t : ℝ} (ht : 0 ≤ t)
    (rowA : ∀ i, ∑ x, A.B t (some i) x = 1) (rowB : ∀ j, ∑ y, B.B t (some j) y = 1)
    (ax : P.real (X ⁻¹' Iic t) = ∑ i, a i * A.B t (some i) none)
    (byy : P.real (Y ⁻¹' Iic t) = ∑ j, b j * B.B t (some j) none) :
    P.real {ω | max (X ω) (Y ω) ≤ t} =
      1 - ∑ i, ∑ j, (a i * b j) * ∑ z,
        exp (t • (lastBlock A B deadA deadB).G) (⟨(some i,some j),by simp⟩ : Live I J) z := by
  have he : {ω | max (X ω) (Y ω) ≤ t} = (X ⁻¹' Iic t) ∩ (Y ⁻¹' Iic t) := by ext; simp
  have h := congrArg ENNReal.toReal (ind.measure_inter_preimage_eq_mul (Iic t) (Iic t)
    measurableSet_Iic measurableSet_Iic)
  rw [he,measureReal_def,h,ENNReal.toReal_mul]
  change P.real (X ⁻¹' Iic t)*P.real (Y ⁻¹' Iic t) = _
  rw [ax,byy]
  simp_rw [last_survival A B deadA deadB _ _ ht (rowA _) (rowB _),mul_sub,mul_one,
    Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum,nb,mul_one,na]
  ring_nf
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end LeanQueueingTheory.Markov.PhaseType.TransientBlock

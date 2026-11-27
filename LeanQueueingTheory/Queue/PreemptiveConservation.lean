import LeanQueueingTheory.Network.ProductBalance
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Preemptive-resume M/M/1 conservation (§6.6)

In a nonempty state a work-conserving server allocates one unit of capacity
among present classes. Memorylessness makes its class-i completion intensity
equal to the allocated fraction divided by the class service mean.
-/
namespace LeanQueueingTheory.Queue.Preemptive
open MeasureTheory Network
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def work (h : I → ℝ) (n : I → ℕ) := ∑ i, h i * (n i : ℝ)

/-- Conditional second moment of the sum of exponential residual lifetimes. -/
noncomputable def second (h : I → ℝ) (n : I → ℕ) := (work h n)^2 + work (fun i => (h i)^2) n

noncomputable def drift (a : I → ℝ) (d : (I → ℕ) → I → ℝ) (F : (I → ℕ) → ℝ) (n : I → ℕ) :=
  ∑ i, (a i * (F (addCustomer n i) - F n) + d n i * (F (removeCustomer n i) - F n))

private theorem work_add (h : I → ℝ) (n : I → ℕ) (i : I) :
    work h (addCustomer n i) = work h n + h i := by
  have e (j : I) : h j * (addCustomer n i j : ℝ) =
      h j * (n j : ℝ) + (if i=j then h i else 0) := by
    by_cases eq : i=j
    · subst j; simp [addCustomer,mul_add]
    · simp [addCustomer,Function.update_of_ne (Ne.symm eq),eq]
  simp [work,e,Finset.sum_add_distrib]

private theorem work_remove (h : I → ℝ) (n : I → ℕ) (i : I) (hn : 0 < n i) :
    work h (removeCustomer n i) = work h n - h i := by
  have hh := work_add h (removeCustomer n i) i
  rw [restore n hn] at hh
  linarith

/-- The departure terms in the quadratic generator cancel for every
work-conserving allocation, including the state with no customers. -/
theorem second_drift (a h : I → ℝ) (d : (I → ℕ) → I → ℝ) (n : I → ℕ)
    (empty : ∀ i, n i=0 → d n i=0)
    (busy : (∑ i, d n i * h i) = if (∀ i, n i=0) then 0 else 1) :
    drift a d (second h) n =
      2*((∑ i, a i * h i^2) - (1-∑ i, a i*h i)*work h n) := by
  classical
  have term (i : I) :
      a i * (second h (addCustomer n i)-second h n) +
        d n i * (second h (removeCustomer n i)-second h n) =
      2*(a i*h i^2) + (2*work h n)*(a i*h i) - (2*work h n)*(d n i*h i) := by
    by_cases hz : n i=0
    · rw [empty i hz]
      simp only [second,work_add]; ring
    · simp only [second,work_add,work_remove _ _ _ (Nat.pos_of_ne_zero hz)]; ring
  simp only [drift,term,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,busy]
  by_cases hz : ∀ i, n i=0
  · simp [hz,work]
  · rw [if_neg hz]; ring

/-- Test the stationary generator with the quadratic workload. Classwise
Little identities translate its first moment into the traffic-weighted
sojourn times. The same law also gives the weighted waiting times. -/
theorem conservation (P : Measure (I → ℕ)) [IsProbabilityMeasure P]
    (a h sojourn : I → ℝ) (d : (I → ℕ) → I → ℝ)
    (empty : ∀ n i, n i=0 → d n i=0)
    (busy : ∀ n, (∑ i, d n i*h i) = if (∀ i, n i=0) then 0 else 1)
    (stable : (∑ i, a i*h i) < 1) (hi : ∀ i, Integrable (fun n : I → ℕ => (n i : ℝ)) P)
    (little : ∀ i, ∫ n : I → ℕ, (n i : ℝ) ∂P = a i * sojourn i)
    (stationary : ∫ n, drift a d (second h) n ∂P = 0) :
    let ρ := ∑ i, a i*h i
    let R := ∑ i, a i*h i^2
    (∑ i, (a i*h i)*sojourn i) = R/(1-ρ) ∧
      (∑ i, (a i*h i)*(sojourn i-h i)) = ρ*R/(1-ρ) := by
  let ρ := ∑ i, a i*h i
  let R := ∑ i, a i*h i^2
  have hw : Integrable (work h) P := integrable_finsetSum _ fun i _ => (hi i).const_mul _
  have e : (∫ n, work h n ∂P) = ∑ i, (a i*h i)*sojourn i := by
    unfold work
    rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (h i))]
    simp_rw [integral_const_mul,little]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [second_drift a h d _ (empty _) (busy _)] at stationary
  change ∫ n, 2*(R-(1-ρ)*work h n) ∂P = 0 at stationary
  rw [integral_const_mul,integral_sub (integrable_const _) (hw.const_mul _),integral_const_mul,e] at stationary
  simp only [integral_const,probReal_univ,one_smul] at stationary
  change _ = R/(1-ρ) ∧ _ = ρ*R/(1-ρ)
  have hn : 1-ρ ≠ 0 := (sub_pos.mpr stable).ne'
  constructor
  · apply (eq_div_iff hn).mpr
    linarith
  · simp_rw [mul_sub,Finset.sum_sub_distrib]
    have hr : (∑ i, (a i*h i)*h i) = R := Finset.sum_congr rfl fun i _ => by ring
    rw [hr]
    apply (eq_div_iff hn).mpr
    linarith

end LeanQueueingTheory.Queue.Preemptive

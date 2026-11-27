import LeanQueueingTheory.Network.ProductBalance
import LeanQueueingTheory.Queue.MM1

/-! # Positive and negative customers in an open Markov queueing network
A completion can leave, send a positive customer or send a one-customer
removal signal. A signal at an empty queue has no effect. The predecessor
counts below include such events on both sides of the balance equation.
-/
namespace LeanQueueingTheory.Network.NegativeCustomers
open MeasureTheory
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

structure Routes (I : Type*) [Fintype I] where
  positive : I → I → ℝ≥0
  negative : I → I → ℝ≥0
  exit : I → ℝ≥0
  row : ∀ i, (exit i : ℝ) + ∑ j, ((positive i j : ℝ) + negative i j) = 1

/-- Incoming mass for one positive arrival or one removal attempt. -/
def gainPlus (w : (I → ℕ) → ℝ) (n : I → ℕ) (j : I) :=
  if n j = 0 then 0 else w (removeCustomer n j)

noncomputable def gainMinus (w : (I → ℕ) → ℝ) (n : I → ℕ) (j : I) :=
  w (addCustomer n j) + if n j = 0 then w n else 0

noncomputable def law (r : I → MM1.Rates) : Measure (I → ℕ) :=
  Measure.pi (fun i => MM1.distribution (r i))

instance (r : I → MM1.Rates) : IsProbabilityMeasure (law r) := by unfold law; infer_instance

noncomputable def weight (r : I → MM1.Rates) := productWeight (fun i => MM1.mass (r i))

omit [DecidableEq I] in
theorem law_mass (r : I → MM1.Rates) (n : I → ℕ) :
    (law r).real {n} = weight r n := by
  rw [law,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => MM1.distribution_real_singleton _ _

theorem shift (r : I → MM1.Rates) (n : I → ℕ) (j : I) :
    weight r (addCustomer n j) = weight r n * (r j).rho := by
  let ρ : I → ℝ≥0 := fun i => ⟨(r i).rho,(r i).rho_nonneg⟩
  have coe (i : I) : ((ρ i : ℝ≥0) : ℝ) = (r i).rho := rfl
  simpa only [coe,weight,mul_one] using product_step (fun i => MM1.mass (r i)) (fun _ _ => 1) ρ
    (fun i k => by change MM1.mass (r i) (k+1)*1 = MM1.mass (r i) k * (r i).rho
                   simp [MM1.mass,pow_succ,mul_assoc]) n j

theorem removal_balance (r : I → MM1.Rates) (n : I → ℕ) (j : I) :
    gainMinus (weight r) n j - weight r n =
      -(r j).rho * (gainPlus (weight r) n j - weight r n) := by
  by_cases h : n j = 0
  · simp [gainMinus,gainPlus,h,shift,mul_comm]
  · have hr := shift r (removeCustomer n j) j
    rw [restore n (Nat.pos_of_ne_zero h)] at hr
    simp only [gainMinus,gainPlus,if_neg h,add_zero,shift]
    linear_combination -hr

/-- Net flow at n from a completion at i. The removed customer is restored
at i before computing the predecessor mass, also for self-routing. -/
noncomputable def completion (R : Routes I) (w : (I → ℕ) → ℝ) (n : I → ℕ) (i : I) : ℝ :=
  let u := fun m => w (addCustomer m i)
  R.exit i * u n + (∑ j, (R.positive i j * gainPlus u n j + R.negative i j * gainMinus u n j))
    - if n i = 0 then 0 else w n

private theorem completion_eq (R : Routes I) (r : I → MM1.Rates) (n : I → ℕ) (i : I) :
    completion R (weight r) n i =
      (r i).rho * ((∑ j, ((R.positive i j : ℝ) - R.negative i j * (r j).rho) *
        (gainPlus (weight r) n j - weight r n)) - (gainPlus (weight r) n i - weight r n)) := by
  let w := weight r
  have a (j : I) : gainPlus (fun m => weight r (addCustomer m i)) n j =
      (r i).rho * gainPlus w n j := by
    by_cases h : n j = 0 <;> simp [gainPlus,h,shift,w,mul_comm]
  have b (j : I) : gainMinus (fun m => weight r (addCustomer m i)) n j =
      (r i).rho * gainMinus w n j := by
    by_cases h : n j = 0 <;> simp [gainMinus,h,shift,w] <;> ring
  have zeroCase : (if n i = 0 then 0 else w n) = (r i).rho * gainPlus w n i := by
    by_cases h : n i = 0
    · simp [gainPlus,h]
    · simpa [gainPlus,h,w,restore n (Nat.pos_of_ne_zero h),mul_comm] using shift r (removeCustomer n i) i
  have term (j : I) :
      (R.positive i j : ℝ) * ((r i).rho * gainPlus w n j) +
        R.negative i j * ((r i).rho * gainMinus w n j) =
      (r i).rho * (((R.positive i j : ℝ)- R.negative i j*(r j).rho) * (gainPlus w n j-w n)) +
        ((R.positive i j : ℝ)+R.negative i j) * ((r i).rho*w n) := by
    linear_combination (R.negative i j : ℝ)*(r i).rho * removal_balance r n j
  unfold completion
  simp only [a,b,term,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  rw [shift,zeroCase]
  change _ = (r i).rho * ((∑ j, _) - (gainPlus w n i - w n))
  change (R.exit i : ℝ) * (w n * (r i).rho) + _ - _ = _
  have hrow := R.row i
  rw [Finset.sum_add_distrib] at hrow
  linear_combination (r i).rho * w n * hrow

/-- The product law satisfies the master equation at every population vector
if the positive/negative traffic equations have a stable solution. -/
theorem global_balance (R : Routes I) (r : I → MM1.Rates) (pos neg speed : I → ℝ≥0)
    (traffic : ∀ j, (pos j : ℝ) + ∑ i, (r i).rho * speed i * R.positive i j =
      (r j).rho * ((speed j : ℝ) + neg j + ∑ i, (r i).rho * speed i * R.negative i j))
    (n : I → ℕ) :
    ∑ i, ((pos i : ℝ) * (gainPlus (weight r) n i - weight r n) +
      neg i * (gainMinus (weight r) n i - weight r n) +
      speed i * completion R (weight r) n i) = 0 := by
  let d := fun j => gainPlus (weight r) n j - weight r n
  let f := fun i j => ((r i).rho * speed i * R.positive i j -
    (r j).rho * ((r i).rho * speed i * R.negative i j)) * d j
  have term (i : I) : (pos i : ℝ) * d i + neg i * (gainMinus (weight r) n i - weight r n) +
      speed i * completion R (weight r) n i =
      ((pos i : ℝ) - (r i).rho * (neg i + (speed i : ℝ))) * d i + ∑ j, f i j := by
    rw [removal_balance,completion_eq]
    dsimp only [d,f]
    simp only [mul_sub,mul_assoc,Finset.mul_sum]
    ring_nf
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  change ∑ i, ((pos i : ℝ) * d i + _ + _) = 0
  simp_rw [term,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := f),←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  simp only [f,←Finset.sum_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
  linear_combination d j * traffic j

end LeanQueueingTheory.Network.NegativeCustomers

import LeanQueueingTheory.Queue.MultiServer
import LeanQueueingTheory.ContinuousTime.PASTA
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Open and closed routing networks: traffic and product balance
Self-routing is included in both the incoming and outgoing sums. A node's
service rate is the total completion intensity at its current population.
-/
namespace LeanQueueingTheory.Network
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

structure Routing (I : Type*) [Fintype I] where
  route : I → I → ℝ≥0
  exitProb : I → ℝ≥0
  row_sum : ∀ i, (∑ j, (route i j : ℝ)) + exitProb i = 1

namespace Routing
variable (R : Routing I)

/-- Total traffic is external traffic plus completed work routed in. -/
def Traffic (external throughput : I → ℝ≥0) : Prop :=
  ∀ j, (throughput j : ℝ) = external j + ∑ i, (throughput i : ℝ) * R.route i j

omit [DecidableEq I] in
theorem exit_flow {e x : I → ℝ≥0} (h : R.Traffic e x) :
    ∑ i, (x i : ℝ)*R.exitProb i = ∑ i, (e i : ℝ) := by
  have hr (i : I) : (x i : ℝ) * R.exitProb i = x i - ∑ j, (x i : ℝ)*R.route i j := by
    rw [← Finset.mul_sum]
    linear_combination (x i : ℝ) * R.row_sum i
  have he (j : I) : (e j : ℝ) = x j - ∑ i, (x i : ℝ)*R.route i j := by linarith only [h j]
  simp_rw [hr, he, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

end Routing

def addCustomer (n : I → ℕ) (i : I) := Function.update n i (n i+1)
def removeCustomer (n : I → ℕ) (i : I) := Function.update n i (n i-1)
noncomputable def productWeight (w : I → ℕ → ℝ) (n : I → ℕ) := ∏ i, w i (n i)

/-- Raising a single coordinate in the network product introduces exactly
the same adjacent ratio as raising the population in that node alone. -/
theorem product_step (w service : I → ℕ → ℝ) (x : I → ℝ≥0)
    (h : ∀ i k, w i (k+1) * service i (k+1) = w i k * x i) (n : I → ℕ) (i : I) :
    productWeight w (addCustomer n i) * service i (n i+1) = productWeight w n * x i := by
  have he : (fun j => w j (addCustomer n i j)) = Function.update (fun j => w j (n j)) i (w i (n i+1)) := by
    ext j
    by_cases hj : j = i <;> simp_all [addCustomer, Function.update]
  unfold productWeight
  rw [he, Finset.prod_update_of_mem (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => w j (n j)) (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase]
  linear_combination (∏ j ∈ Finset.univ.erase i, w j (n j))*h i (n i)

omit [Fintype I] in
theorem restore (n : I → ℕ) {j : I} (hj : 0 < n j) :
    addCustomer (removeCustomer n j) j = n := by
  ext i
  by_cases h : i = j <;> simp [addCustomer,removeCustomer,Function.update,h,Nat.sub_add_cancel hj]

/-- Incoming flow ending with an arrival at j balances the service flow at j.
A predecessor reached by routing is obtained by undoing that arrival first. -/
theorem node_balance (R : Routing I) {e x : I → ℝ≥0} (ht : R.Traffic e x)
    (w service : I → ℕ → ℝ) (h : ∀ i k, w i (k+1)*service i (k+1) = w i k*x i)
    (n : I → ℕ) {j : I} (hj : 0 < n j) :
    let m := removeCustomer n j
    productWeight w m * e j +
      (∑ i, productWeight w (addCustomer m i) * service i (m i+1) * R.route i j)
      = productWeight w n * service j (n j) := by
  intro m
  simp_rw [product_step w service x h]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_add, ← ht j]
  have hback := product_step w service x h m j
  have hn : m j + 1 = n j := by simp [m,removeCustomer,Nat.sub_add_cancel hj]
  rw [show addCustomer m j = n from restore n hj, hn] at hback
  exact hback.symm

/-- Incoming flow from exits to the outside balances outgoing external arrivals. -/
theorem external_balance (R : Routing I) {e x : I → ℝ≥0} (ht : R.Traffic e x)
    (w service : I → ℕ → ℝ) (h : ∀ i k, w i (k+1)*service i (k+1) = w i k*x i)
    (n : I → ℕ) :
    (∑ i, productWeight w (addCustomer n i) * service i (n i+1) * R.exitProb i) =
      productWeight w n * ∑ i, (e i : ℝ) := by
  simp_rw [product_step w service x h, mul_assoc, ← Finset.mul_sum, R.exit_flow ht]

/-- The candidate joint law of stable open Markovian multiserver nodes. Each
local law is the normalized M/M/s law in units of its own service rate. -/
noncomputable def jacksonLaw (load : I → ℝ≥0) (servers : I → ℕ)
    (hs : ∀ i, 0 < servers i) (hl : ∀ i, (load i : ℝ) < servers i) : Measure (I → ℕ) :=
  Measure.pi (fun i => ((Queue.MultiServer.rates (load i) (servers i) (hs i) none).pmf
    (Queue.MultiServer.infinite_normalizer _ _ (hs i) (hl i)).summable).toMeasure)

instance (load : I → ℝ≥0) (servers : I → ℕ) (hs : ∀ i, 0 < servers i) (hl : ∀ i, (load i : ℝ) < servers i) :
    IsProbabilityMeasure (jacksonLaw load servers hs hl) := by unfold jacksonLaw; infer_instance

omit [DecidableEq I] in
theorem jackson_mass (load : I → ℝ≥0) (servers : I → ℕ)
    (hs : ∀ i, 0 < servers i) (hl : ∀ i, (load i : ℝ) < servers i) (n : I → ℕ) :
    (jacksonLaw load servers hs hl).real {n} =
      productWeight (fun i => (Queue.MultiServer.rates (load i) (servers i) (hs i) none).mass) n := by
  rw [jacksonLaw,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => BirthDeath.Rates.singleton_mass _ _ _

omit [DecidableEq I] in
theorem jackson_independent (load : I → ℝ≥0) (servers : I → ℕ)
    (hs : ∀ i, 0 < servers i) (hl : ∀ i, (load i : ℝ) < servers i) :
    iIndepFun (fun i (n : I → ℕ) => n i) (jacksonLaw load servers hs hl) :=
  iIndepFun_pi (fun _ => measurable_id.aemeasurable)

/-- With arbitrary per-node service speeds, the actual product-law singleton
masses satisfy the network node-balance equations under the traffic equations. -/
theorem jackson_node_balance (R : Routing I) (load speed e : I → ℝ≥0)
    (servers : I → ℕ) (hs : ∀ i, 0 < servers i) (hl : ∀ i, (load i : ℝ) < servers i)
    (ht : R.Traffic e (fun i => load i * speed i)) (n : I → ℕ) (j : I) (hj : 0 < n j) :
    let m := removeCustomer n j
    let p := fun z => (jacksonLaw load servers hs hl).real {z}
    let d := fun i k => ((min k (servers i) : ℕ) : ℝ) * speed i
    p m * e j + (∑ i, p (addCustomer m i) * d i (m i+1) * R.route i j) = p n * d j (n j) := by
  dsimp only
  simp_rw [jackson_mass]
  apply node_balance R ht (fun i => (Queue.MultiServer.rates (load i) (servers i) (hs i) none).mass)
    (fun i k => ((min k (servers i) : ℕ) : ℝ) * speed i) _ n hj
  intro i k
  let r := Queue.MultiServer.rates (load i) (servers i) (hs i) none
  have h := (r.mass_balance.detailedBalance k).symm
  change r.mass (k+1)*(↑(min (k+1) (servers i)) * (speed i : ℝ)) =
    r.mass k * ((load i : ℝ) * speed i)
  rw [← mul_assoc, ← mul_assoc]
  exact congrArg (· * (speed i : ℝ)) h

end LeanQueueingTheory.Network

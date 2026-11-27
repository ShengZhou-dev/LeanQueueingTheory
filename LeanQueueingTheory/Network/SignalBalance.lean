import LeanQueueingTheory.Network.Signals
import LeanQueueingTheory.Network.JacksonProcess

/-! # Geometric population shifts and the traffic coefficients of signals

These identities hold against every bounded observable of the entire
network. A triggered transfer and a random batch removal have different
traffic contributions, including when a source and a destination coincide.
-/
namespace LeanQueueingTheory.Network.Signals
open MeasureTheory ProbabilityTheory Set NegativeCustomers
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (q : I → MM1.Rates)

def occupied (i : I) := {n : I → ℕ | 0<n i}
noncomputable def load (i : I) : ℝ≥0 := ⟨(q i).rho,(q i).rho_nonneg⟩

theorem occupied_measure (i : I) :
    (law q).restrict (occupied i) = load q i • (law q).map (fun n => addCustomer n i) := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.restrict_apply (measurableSet_singleton _),Measure.smul_apply,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  by_cases h : 0<n i
  · have left : {n} ∩ occupied i = {n} := inter_eq_left.mpr (singleton_subset_iff.mpr h)
    have pre : (fun x => addCustomer x i) ⁻¹' {n} = {removeCustomer n i} := by
      ext x
      change addCustomer x i = n ↔ x = removeCustomer n i
      exact ⟨fun e => (Jackson.remove_add x i).symm.trans (congrArg (fun m => removeCustomer m i) e),
        fun e => e ▸ restore n h⟩
    rw [pre,left,ENNReal.smul_def,smul_eq_mul]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))).mp
    simp only [ENNReal.toReal_mul,ENNReal.coe_toReal,←measureReal_def,law_mass]
    have e := shift q (removeCustomer n i) i
    rw [restore n h] at e
    change weight q n = (q i).rho * weight q (removeCustomer n i)
    exact e.trans (mul_comm ..)
  · have left : {n} ∩ occupied i = ∅ := by ext m; simp [occupied]; grind
    have pre : (fun x => addCustomer x i) ⁻¹' {n} = ∅ := by
      ext x
      change (addCustomer x i=n) ↔ False
      exact ⟨fun e => h (e ▸ (by simp [addCustomer] : 0<addCustomer x i i)),False.elim⟩
    simp [pre,left]

noncomputable def delta (i : I) (f : (I → ℕ) → ℝ) :=
  (∫ n, f (addCustomer n i) ∂law q) - ∫ n, f n ∂law q

theorem occupied_integral (i : I) (f : (I → ℕ) → ℝ) :
    (∫ n in occupied i, f n ∂law q) = (q i).rho * ∫ n, f (addCustomer n i) ∂law q := by
  rw [occupied_measure,integral_smul_nnreal_measure,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rfl

/-- Apply a mark on a nonempty source after removing one customer.
The independent remainder again has the original product law. -/
theorem operated (i : I) (g : (I → ℕ) → I → ℕ) (f : (I → ℕ) → ℝ) (bound : ∀ n, ‖f n‖ ≤ 1) :
    (∫ n, f (if 0<n i then g (removeCustomer n i) else n) ∂law q) - (∫ n, f n ∂law q) =
      (q i).rho * ((∫ n, f (g n) ∂law q) - (∫ n, f n ∂law q) - delta q i f) := by
  let S := occupied i
  let d := fun n => f (g (removeCustomer n i))-f n
  have int (a : (I → ℕ) → I → ℕ) : Integrable (fun n => f (a n)) (law q) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun n => bound (a n))
  have hi : Integrable f (law q) := int id
  rw [←integral_sub (int _) hi]
  have fn (n : I → ℕ) : f (if 0<n i then g (removeCustomer n i) else n)-f n = S.indicator d n := by
    by_cases h : 0<n i <;> simp [S,occupied,h,d,Set.indicator]
  simp_rw [fn]
  rw [integral_indicator MeasurableSet.of_discrete,occupied_integral]
  simp only [d,Jackson.remove_add]
  rw [integral_sub (int g) (int _)]
  unfold delta
  ring

def removeMany (n : I → ℕ) (i : I) (k : ℕ) := Function.update n i (n i-k)
noncomputable def removalFactor (ρ : ℝ) (k : ℕ) := ∑ j ∈ Finset.range k, ρ^(j+1)

theorem remove_many_balance (i : I) (k : ℕ) (f : (I → ℕ) → ℝ) (bound : ∀ n, ‖f n‖ ≤ 1) :
    (∫ n, f (removeMany n i k) ∂law q)-(∫ n, f n ∂law q) =
      -removalFactor (q i).rho k * delta q i f := by
  induction k with
  | zero => simp [removeMany,removalFactor]
  | succ k ih =>
    have e (n : I → ℕ) : removeMany n i (k+1) =
        (if 0<n i then removeMany (removeCustomer n i) i k else n) := by
      ext j
      by_cases h : j=i <;> by_cases hn : 0<n i <;>
        simp [removeMany,removeCustomer,Function.update,h,hn] <;> omega
    simp_rw [e]
    rw [operated q i (fun n => removeMany n i k) f bound,ih]
    have factor : removalFactor (q i).rho (k+1) = (q i).rho + (q i).rho*removalFactor (q i).rho k := by
      unfold removalFactor
      rw [Finset.sum_range_succ',Finset.mul_sum]
      simp only [zero_add,pow_one]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _; rw [pow_succ']
    rw [factor]; ring

theorem trigger_balance (i j : I) (f : (I → ℕ) → ℝ) (bound : ∀ n, ‖f n‖ ≤ 1) :
    (∫ n, f (applyAction n (.trigger i j)) ∂law q)-(∫ n, f n ∂law q) =
      (q i).rho * (delta q j f-delta q i f) := by
  have e (n : I → ℕ) : applyAction n (.trigger i j) =
      if 0<n i then addCustomer (removeCustomer n i) j else n := by
    by_cases h : n i=0 <;> simp [applyAction,h,Nat.pos_iff_ne_zero]
  simp_rw [e]
  exact operated q i (fun n => addCustomer n j) f bound

end LeanQueueingTheory.Network.Signals

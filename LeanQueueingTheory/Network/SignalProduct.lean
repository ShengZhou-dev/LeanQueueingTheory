import LeanQueueingTheory.Network.SignalTraffic

/-! # A necessary and sufficient traffic test for a geometric product law -/
namespace LeanQueueingTheory.Network.Signals
open MeasureTheory ProbabilityTheory Set NegativeCustomers Markov
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem probability_after (K : Kernel (I → ℕ) (I → ℕ)) [IsMarkovKernel K]
    (π : Measure (I → ℕ)) (S : Set (I → ℕ)) :
    (∫ n, actionMean K (S.indicator 1) n ∂π) = (K ∘ₘ π).real S := by
  simp only [actionMean,integral_indicator_one (MeasurableSet.of_discrete : MeasurableSet S)]
  rw [measureReal_def,Measure.bind_apply MeasurableSet.of_discrete K.aemeasurable]
  exact integral_toReal Measurable.of_discrete.aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)

theorem occupied_test (q : I → MM1.Rates) (i j : I) :
    delta q j ((occupied i).indicator 1) = basis i (1-(q i).rho) j := by
  have occ := occupied_integral q i (fun _ => (1:ℝ))
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one] at occ
  have mass : (law q).real (occupied i) = (q i).rho := by simpa [measureReal_def] using occ
  by_cases e : i=j
  · subst j
    have h (n : I → ℕ) : (occupied i).indicator (1 : (I → ℕ) → ℝ) (addCustomer n i) = 1 :=
      indicator_of_mem (by simp [occupied,addCustomer]) _
    simp [delta,h,basis,integral_indicator_one MeasurableSet.of_discrete,mass]
  · have h (n : I → ℕ) : (occupied i).indicator (1 : (I → ℕ) → ℝ) (addCustomer n j) =
        (occupied i).indicator 1 n := by
      by_cases hn : 0<n i <;> simp [occupied,Set.indicator,addCustomer,Function.update,e,hn]
    simp [delta,h,basis,e]

namespace Model
variable (M : Model I) (q : I → MM1.Rates) (a o : I → I → ℝ)
variable (hA : ∀ i, Represents q (response (M.signalMarks i)) (a i))
variable (hO : ∀ i, Represents q (response (M.completionMarks i)) (o i))

include hA hO
/-- Each clock contributes its intensity times its displacement coefficient.
Testing occupancy of one queue at a time also shows necessity, including
when that queue has zero load. -/
theorem product_iff : M.kernel.Invariant (law q) ↔ ∀ i, M.traffic q a o i = 0 := by
  have h (S : Set (I → ℕ)) := M.traffic_effect q a o hA hO (S.indicator 1)
    (fun n => by by_cases hn : n ∈ S <;> simp [Set.indicator,hn])
  simp_rw [probability_after,integral_indicator_one MeasurableSet.of_discrete] at h
  constructor
  · intro inv i
    have e := h (occupied i)
    rw [show M.kernel ∘ₘ law q = law q from inv,sub_self,mul_zero] at e
    simp only [occupied_test,basis,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (sub_pos.mpr (q i).rho_lt_one).ne'
  · intro balance
    apply Measure.ext_of_singleton
    intro n
    have e := h {n}
    simp only [balance,zero_mul,Finset.sum_const_zero] at e
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left
      (NNReal.coe_ne_zero.mpr M.selection.positive.ne'))
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp eq

theorem stationary_product (balance : ∀ i, M.traffic q a o i=0) (t : ℝ≥0) :
    (Uniformization.transition M.kernel M.selection.speed t).Invariant (law q) :=
  Uniformization.invariant _ ((M.product_iff q a o hA hO).mpr balance) _

theorem unique_product (balance : ∀ i, M.traffic q a o i=0)
    (conn : ∀ n m, Relation.ReflTransGen (fun n m => 0<M.kernel n {m}) n m)
    (π : Measure (I → ℕ)) [IsProbabilityMeasure π] (inv : M.kernel.Invariant π) : π = law q :=
  invariant_unique _ _ _ inv ((M.product_iff q a o hA hO).mpr balance) conn

end Model
end LeanQueueingTheory.Network.Signals

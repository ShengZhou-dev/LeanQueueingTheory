import LeanQueueingTheory.Queue.PhaseQueueBlocks
import LeanQueueingTheory.Markov.LevelNecessity

/-! # Calendar-time stability for independent PH arrival and service clocks -/
namespace LeanQueueingTheory.Queue.PhaseQueue
open Markov Markov.PhaseType Markov.QuasiBirthDeath PhaseClock
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  (A : Representation I) (S : Representation H)

noncomputable def correction (x : I × H) :=
  frequency S * BatchMarkov.potential S x.2 - frequency A * BatchMarkov.potential A x.1

omit [DecidableEq I] in
private theorem arrival_terms (b : H) (m : I → ℝ≥0) (f : I × H → ℝ) :
    (∑ y : I × H,((if b=y.2 then m y.1 else 0 : ℝ≥0):ℝ)*f y)=∑ k,(m k:ℝ)*f (k,b) := by
  simp [Fintype.sum_prod_type,apply_ite ((↑) : ℝ≥0 → ℝ),ite_mul]

omit [DecidableEq H] in
private theorem service_terms (a : I) (m : H → ℝ≥0) (f : I × H → ℝ) :
    (∑ y : I × H,((if a=y.1 then m y.2 else 0 : ℝ≥0):ℝ)*f y)=∑ k,(m k:ℝ)*f (a,k) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp [apply_ite ((↑) : ℝ≥0 → ℝ),ite_mul]

private theorem clock_drift (i : I) (c : ℝ) :
    (∑ k,(reset A i k:ℝ)*(c+(frequency A*BatchMarkov.potential A k-frequency A*BatchMarkov.potential A i)))+
    (∑ k,(silent A i k:ℝ)*(frequency A*BatchMarkov.potential A k-frequency A*BatchMarkov.potential A i))=
    (exit A i:ℝ)*c+((exit A i:ℝ)-frequency A) := by
  have rs : (∑ k,(reset A i k:ℝ))=(exit A i:ℝ):=by exact_mod_cast reset_sum A i
  rw [←corrected_phase A i]
  simp only [mul_add,add_mul,Finset.sum_add_distrib,←Finset.sum_mul,rs]
  ring

theorem net_drift (i : I) (j : H) : let Q:=(blocks A S).strip
    ((blocks A S).speed:ℝ)*(∑ l,(Q.mark (i,j) l:ℝ)*Q.shift (correction A S) (i,j) l)=frequency A-frequency S := by
  dsimp only
  rw [(blocks A S).shift_bulk]
  simp only [blocks,NNReal.coe_add,add_mul,Finset.sum_add_distrib]
  rw [arrival_terms j,arrival_terms j,service_terms i,service_terms i]
  let a := fun k => frequency A*BatchMarkov.potential A k
  let b := fun k => frequency S*BatchMarkov.potential S k
  have u (k) : 1+correction A S (k,j)-correction A S (i,j)= -(-1+(a k-a i)) := by unfold correction a; ring
  have v (k) : correction A S (k,j)-correction A S (i,j)= -(a k-a i) := by unfold correction a; ring
  have w (k) : correction A S (i,k)-correction A S (i,j)=b k-b j := by unfold correction b; ring
  have d (k) : -1+correction A S (i,k)-correction A S (i,j)= -1+(b k-b j) := by unfold correction b; ring
  simp only [u,v,w,d,mul_neg,Finset.sum_neg_distrib]
  linarith [clock_drift A i (-1),clock_drift S j (-1)]

private theorem per_tick (x : I×H) : let B:=blocks A S
    (∑ l,(B.strip.mark x l:ℝ)*B.strip.shift (correction A S) x l)=(frequency A-frequency S)/(B.speed:ℝ) := by
  exact (eq_div_iff (NNReal.coe_pos.mpr (blocks A S).positive).ne').mpr
    ((mul_comm _ _).trans (net_drift A S x.1 x.2))

variable [Nonempty I] [Nonempty H]
  [MeasurableSpace (StripState I (I×H))] [MeasurableSingletonClass (StripState I (I×H))]

theorem stationary (load : frequency A<frequency S) : let B:=blocks A S
    ∃ μ : Measure (StripState I (I×H)),IsProbabilityMeasure μ ∧
      ∀ t,(Uniformization.transition B.events.kernel B.speed t).Invariant μ := by
  apply (blocks A S).strip.stable_of_corrector (correction A S) (per_tick A S)
  exact div_neg_of_neg_of_pos (sub_neg.mpr load) (NNReal.coe_pos.mpr (blocks A S).positive)

theorem stationary_iff (conn : (blocks A S).events.Communicates) : let B:=blocks A S
    (∃ μ : Measure (StripState I (I×H)),IsProbabilityMeasure μ ∧
      ∀ t,(Uniformization.transition B.events.kernel B.speed t).Invariant μ) ↔ frequency A<frequency S := by
  refine ⟨?_,stationary A S⟩
  rintro ⟨μ,hm,inv⟩
  let := hm
  have neg := (blocks A S).strip.necessary_of_corrector (correction A S) (per_tick A S) conn μ
    ((Uniformization.invariant_iff _ (blocks A S).positive μ).mp inv)
  by_contra! h
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr h) (blocks A S).speed.coe_nonneg)) neg

end LeanQueueingTheory.Queue.PhaseQueue

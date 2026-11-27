import LeanQueueingTheory.Queue.PhaseMultiBlocks
import LeanQueueingTheory.Markov.LevelNecessity

/-! # PH/M/s stability in physical time -/
namespace LeanQueueingTheory.Queue.PhaseMulti
open Markov Markov.PhaseType Markov.QuasiBirthDeath PhaseClock
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (A : Representation I) (b : ℕ) (r : ℝ≥0)

noncomputable def correction (i : I) := -(frequency A * BatchMarkov.potential A i)

theorem net_drift (i : I) : let B:=blocks A b r
    (B.speed:ℝ)*(∑ l,(B.strip.mark i l:ℝ)*B.strip.shift (correction A) i l)=frequency A-service b r := by
  dsimp only
  rw [(blocks A b r).shift_bulk]
  simp only [blocks,apply_ite ((↑) : ℝ≥0 → ℝ),NNReal.coe_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  let h:=fun j => frequency A*BatchMarkov.potential A j
  have u (j) : 1+correction A j-correction A i=1-(h j-h i) := by unfold correction h; ring
  have v (j) : correction A j-correction A i= -(h j-h i) := by unfold correction h; ring
  have e:=corrected_phase A i
  have rs : (∑ j,(reset A i j:ℝ))=(exit A i:ℝ):=by exact_mod_cast reset_sum A i
  simp only [add_mul,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] at e
  simp only [u,v,mul_sub,mul_one,Finset.sum_sub_distrib,mul_neg,Finset.sum_neg_distrib,rs,add_sub_cancel_right]
  dsimp only [h]
  linarith

private theorem per_tick (i : I) : let B:=blocks A b r
    (∑ l,(B.strip.mark i l:ℝ)*B.strip.shift (correction A) i l)=(frequency A-service b r)/(B.speed:ℝ) := by
  exact (eq_div_iff (NNReal.coe_pos.mpr (blocks A b r).positive).ne').mpr ((mul_comm _ _).trans (net_drift A b r i))

variable [Nonempty I] [MeasurableSpace (StripState (Low b I) I)] [MeasurableSingletonClass (StripState (Low b I) I)]

theorem stationary (load : frequency A<service b r) : let B:=blocks A b r
    ∃ μ : Measure (StripState (Low b I) I),IsProbabilityMeasure μ ∧
      ∀ t,(Uniformization.transition B.events.kernel B.speed t).Invariant μ := by
  apply (blocks A b r).strip.stable_of_corrector (correction A) (per_tick A b r)
  exact div_neg_of_neg_of_pos (sub_neg.mpr load) (NNReal.coe_pos.mpr (blocks A b r).positive)

theorem stationary_iff (conn : (blocks A b r).events.Communicates) : let B:=blocks A b r
    (∃ μ : Measure (StripState (Low b I) I),IsProbabilityMeasure μ ∧
      ∀ t,(Uniformization.transition B.events.kernel B.speed t).Invariant μ) ↔ frequency A<service b r := by
  refine ⟨?_,stationary A b r⟩
  rintro ⟨μ,hm,inv⟩
  let := hm
  have neg := (blocks A b r).strip.necessary_of_corrector (correction A) (per_tick A b r) conn μ
    ((Uniformization.invariant_iff _ (blocks A b r).positive μ).mp inv)
  by_contra! h
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr h) (blocks A b r).speed.coe_nonneg)) neg

end LeanQueueingTheory.Queue.PhaseMulti

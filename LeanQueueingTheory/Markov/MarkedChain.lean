import LeanQueueingTheory.Probability.IidSequence
import Mathlib.MeasureTheory.Integral.Prod

/-! # A discrete Markov trajectory driven by iid marks -/
namespace LeanQueueingTheory.Markov.MarkedChain
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability.IidSequence
open scoped ENNReal

variable {I M : Type*}
def after (step : I → M → I) : ℕ → I → (ℕ → M) → I
  | 0, i, _ => i
  | n+1, i, w => after step n (step i (w 0)) (suffix 1 w)

theorem after_succ_last (step : I → M → I) (n : ℕ) (i : I) (w : ℕ → M) :
    after step (n+1) i w = step (after step n i w) (w n) := by
  induction n generalizing i w with
  | zero => rfl
  | succ n ih => simpa only [after, suffix,Nat.add_comm 1 n] using ih (step i (w 0)) (suffix 1 w)

theorem after_congr (step : I → M → I) (n : ℕ) (i : I) {w v : ℕ → M}
    (h : ∀ j < n, w j = v j) : after step n i w = after step n i v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [after_succ_last, after_succ_last, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem after_absorbing (step : I → M → I) {i : I} (h : ∀ m, step i m = i) (n : ℕ) (w : ℕ → M) :
    after step n i w = i := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [after, h, ih]

variable [MeasurableSpace M] [Countable M] [MeasurableSingletonClass M] [MeasurableSpace I]

@[fun_prop] theorem measurable_after (step : I → M → I) (n : ℕ) (i : I) :
    Measurable (after step n i) := by
  induction n generalizing i with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable (fun z : M × (ℕ → M) => after step n (step i z.1) z.2) :=
      measurable_from_prod_countable_right (fun m => ih (step i m))
    exact h.comp ((measurable_pi_apply 0).prodMk (measurable_suffix 1))

/-- One-step backward equation derived from the product measure of the marks. -/
theorem backward [Fintype M] (μ : Measure M) [IsProbabilityMeasure μ] (step : I → M → I)
    (i : I) (n : ℕ) {B : Set I} (hB : MeasurableSet B) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    P.real ((after step (n+1) i) ⁻¹' B) =
      ∑ m, μ.real {m} * P.real ((after step n (step i m)) ⁻¹' B) := by
  intro P
  let D : Set (M × (ℕ → M)) := {z | after step n (step i z.1) z.2 ∈ B}
  have hD : MeasurableSet D :=
    (measurable_from_prod_countable_right (fun m => measurable_after step n (step i m))) hB
  have h : P.real ((after step (n+1) i) ⁻¹' B) = (μ.prod P).real D :=
    (head_tail_law μ).measureReal_eq (p := fun z => z ∈ D) hD
  rw [h, measureReal_def, Measure.prod_apply hD, lintegral_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro m _
    rw [ENNReal.toReal_mul, mul_comm]
    rfl
  · intro m _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

end LeanQueueingTheory.Markov.MarkedChain

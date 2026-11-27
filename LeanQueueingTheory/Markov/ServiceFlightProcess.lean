import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-! # A Markov process observed between successive service events

At an event the process starts a deterministic flight from its new state.
The end of that flight is followed by a Markov transition. Summing over
finite numbers of intervening events defines the minimal observation law,
including when no common lower bound on holding times is available.
-/
namespace LeanQueueingTheory.Markov.ServiceFlight
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]

structure Model (E X : Type*) [MeasurableSpace E] [MeasurableSpace X] where
  duration : E → ℝ
  measurable_duration : Measurable duration
  nonneg : ∀ z, 0 ≤ duration z
  observe : E × ℝ → X
  measurable_observe : Measurable observe
  jump : Kernel E E
  markov : IsMarkovKernel jump

attribute [instance] Model.markov
variable (M : Model E X)

noncomputable def within (f : X → ℝ≥0∞) : ℕ → E × ℝ → ℝ≥0∞
  | 0, _ => 0
  | n+1, p => if p.2 < M.duration p.1 then f (M.observe p)
      else ∫⁻ z, within f n (z,p.2-M.duration p.1) ∂M.jump p.1

theorem within_measurable {f : X → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable (within M f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    apply Measurable.ite (measurableSet_lt measurable_snd (M.measurable_duration.comp measurable_fst))
      (hf.comp M.measurable_observe)
    let K : Kernel (E × ℝ) E := M.jump.comap Prod.fst measurable_fst
    apply Measurable.lintegral_kernel_prod_right' (κ := K)
      (f := fun p : (E × ℝ) × E => within M f n (p.2,p.1.2-M.duration p.1.1))
    exact ih.comp (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).sub
      (M.measurable_duration.comp (measurable_fst.comp measurable_fst))))

theorem within_mono (f : X → ℝ≥0∞) : Monotone (within M f) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun _ => bot_le
  | succ n ih =>
    intro p
    simp only [within]
    split
    · rfl
    · exact lintegral_mono fun z => ih (z,_)

theorem within_bound {f : X → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) (n : ℕ) (p : E × ℝ) :
    within M f n p ≤ 1 := by
  induction n generalizing p with
  | zero => exact bot_le
  | succ n ih =>
    rw [within]
    split
    · exact hf _
    · exact (lintegral_mono (fun z => ih (z,_))).trans_eq (by simp)

noncomputable def future (f : X → ℝ≥0∞) (p : E × ℝ) := ⨆ n, within M f n p

@[fun_prop] theorem measurable_future {f : X → ℝ≥0∞} (hf : Measurable f) : Measurable (future M f) :=
  Measurable.iSup (within_measurable M hf)

theorem future_bound {f : X → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) (p : E × ℝ) : future M f p ≤ 1 :=
  iSup_le (fun n => within_bound M hf n p)

theorem future_equation {f : X → ℝ≥0∞} (hf : Measurable f) (z : E) (t : ℝ) :
    future M f (z,t) = if t < M.duration z then f (M.observe (z,t))
      else ∫⁻ y, future M f (y,t-M.duration z) ∂M.jump z := by
  rw [future, ← (show (⨆ n, within M f (n+1) (z,t)) = ⨆ n, within M f n (z,t) from
    (show Monotone (fun n => within M f n (z,t)) from fun _ _ h => within_mono M f h _).iSup_nat_add 1)]
  by_cases ht : t < M.duration z
  · simp [within,ht]
  · simp only [within,if_neg ht,future]
    symm
    apply lintegral_iSup
    · exact fun n => (within_measurable M hf n).comp (measurable_id.prodMk measurable_const)
    · exact fun _ _ h y => within_mono M f h (y,_)

end LeanQueueingTheory.Markov.ServiceFlight

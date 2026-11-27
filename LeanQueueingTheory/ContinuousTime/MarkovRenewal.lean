import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.Nat.Find

/-! # Markov renewals and their semi-Markov interpolation (definitions 2.13–2.14)

The kernel is the conditional joint law of the next state and holding time
given the entire finite history, expressed on history events. Strictly increasing,
unbounded epochs give a unique holding interval at every observation time. -/
namespace LeanQueueingTheory.ContinuousTime
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

def jumpHistory (X : ℕ → Ω → E) (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω)
    (i : Fin (n+1)) := (X i ω, T i ω)

/-- Nonexplosive Markov renewal model with a homogeneous stochastic kernel. -/
structure MarkovRenewal (P : Measure Ω) (E : Type*) [MeasurableSpace E] where
  state : ℕ → Ω → E
  epoch : ℕ → Ω → ℝ≥0
  state_measurable : ∀ n, Measurable (state n)
  epoch_measurable : ∀ n, Measurable (epoch n)
  starts : ∀ ω, epoch 0 ω = 0
  increasing : ∀ ω, StrictMono (fun n => epoch n ω)
  unbounded : ∀ ω t, ∃ n, t < epoch (n+1) ω
  kernel : Kernel E (E × ℝ≥0)
  stochastic : IsMarkovKernel kernel
  step : ∀ n (H : Set (Fin (n+1) → E × ℝ≥0)) (D : Set (E × ℝ≥0)),
    MeasurableSet H → MeasurableSet D →
    P (jumpHistory state epoch n ⁻¹' H ∩
      (fun ω => (state (n+1) ω, epoch (n+1) ω - epoch n ω)) ⁻¹' D) =
      ∫⁻ ω in jumpHistory state epoch n ⁻¹' H, kernel (state n ω) D ∂P

namespace MarkovRenewal
variable {P : Measure Ω} (M : MarkovRenewal P E)

/-- Forgetting the holding time gives the transition law of the embedded chain. -/
theorem embedded_step (n : ℕ) {H : Set (Fin (n+1) → E × ℝ≥0)} {D : Set E}
    (hH : MeasurableSet H) (hD : MeasurableSet D) :
    P (jumpHistory M.state M.epoch n ⁻¹' H ∩ M.state (n+1) ⁻¹' D) =
      ∫⁻ ω in jumpHistory M.state M.epoch n ⁻¹' H, (M.kernel (M.state n ω)).map Prod.fst D ∂P := by
  simp_rw [Measure.map_apply measurable_fst hD]
  exact M.step n H (Prod.fst ⁻¹' D) hH (measurable_fst hD)

/-- Textbook transition probabilities jointly specify the destination and an upper
bound on its holding time, with arbitrary dependence between those coordinates. -/
theorem next_state_holding (n : ℕ) [MeasurableSingletonClass E] (j : E) (t : ℝ≥0)
    {H : Set (Fin (n+1) → E × ℝ≥0)} (hH : MeasurableSet H) :
    P (jumpHistory M.state M.epoch n ⁻¹' H ∩ {ω | M.state (n+1) ω = j ∧
      M.epoch (n+1) ω - M.epoch n ω ≤ t}) =
    ∫⁻ ω in jumpHistory M.state M.epoch n ⁻¹' H,
      M.kernel (M.state n ω) ({j} ×ˢ Iic t) ∂P :=
  M.step n H _ hH ((measurableSet_singleton j).prod measurableSet_Iic)

noncomputable def intervalIndex (t : ℝ≥0) (ω : Ω) := Nat.find (M.unbounded ω t)

theorem intervalIndex_spec (t : ℝ≥0) (ω : Ω) :
    M.epoch (M.intervalIndex t ω) ω ≤ t ∧ t < M.epoch (M.intervalIndex t ω + 1) ω := by
  refine ⟨?_, Nat.find_spec (M.unbounded ω t)⟩
  cases h : M.intervalIndex t ω with
  | zero => rw [M.starts]; exact zero_le
  | succ n =>
    have hn : n < Nat.find (M.unbounded ω t) := by change n < M.intervalIndex t ω; omega
    exact le_of_not_gt (Nat.find_min (M.unbounded ω t) hn)

theorem intervalIndex_eq {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (hl : M.epoch n ω ≤ t) (hr : t < M.epoch (n+1) ω) : M.intervalIndex t ω = n := by
  apply (Nat.find_eq_iff _).mpr
  refine ⟨hr, fun m hm => not_lt.mpr ?_⟩
  exact ((M.increasing ω).monotone (Nat.succ_le_of_lt hm)).trans hl

/-- State seen at a real observation time. -/
noncomputable def semiMarkov (t : ℝ≥0) (ω : Ω) := M.state (M.intervalIndex t ω) ω

theorem semiMarkov_of_interval {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (hl : M.epoch n ω ≤ t) (hr : t < M.epoch (n+1) ω) : M.semiMarkov t ω = M.state n ω := by
  rw [semiMarkov, M.intervalIndex_eq hl hr]

theorem semiMarkov_at_epoch (n : ℕ) (ω : Ω) : M.semiMarkov (M.epoch n ω) ω = M.state n ω :=
  M.semiMarkov_of_interval le_rfl (M.increasing ω (Nat.lt_succ_self n))

theorem measurable_semiMarkov : Measurable (fun z : ℝ≥0 × Ω => M.semiMarkov z.1 z.2) :=
  Measurable.find (fun n => (M.state_measurable n).comp measurable_snd)
    (fun n => measurableSet_lt measurable_fst ((M.epoch_measurable (n+1)).comp measurable_snd))
    (fun z => M.unbounded z.2 z.1)

end MarkovRenewal
end LeanQueueingTheory.ContinuousTime

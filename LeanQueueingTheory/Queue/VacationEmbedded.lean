import LeanQueueingTheory.Queue.VacationBacklog
import LeanQueueingTheory.Probability.PGFUniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Stationary departure recursion with a general busy-start population

At an empty departure a new busy period starts with a fresh positive number
B of customers. At a nonempty departure the waiting customers start service
immediately. In either case the next service adds an independent count A.
This first-row modification is exactly the embedded kernel (6.7.4–5). -/
namespace LeanQueueingTheory.Queue.VacationEmbedded
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

noncomputable def G (Q : Measure ℕ) (z : ℝ) := ∫ n, z^n ∂Q

theorem power_bound {z : ℝ} (hz : z ∈ Icc 0 1) (n : ℕ) : ‖z^n‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz.1 _)]
  exact pow_le_one₀ hz.1 hz.2

theorem integral_power {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {f : Ω → ℕ} (hf : Measurable f) {z : ℝ} (hz : z ∈ Icc 0 1) : Integrable (fun ω => z^f ω) P :=
  Integrable.of_bound (Measurable.of_discrete.comp hf).aestronglyMeasurable 1
    (ae_of_all _ fun ω => power_bound hz (f ω))

/-- Approach from the left only, so no exponential moment of the stationary
population is required. -/
theorem G_limit (Q : Measure ℕ) [IsProbabilityMeasure Q] : Tendsto (G Q) (𝓝[<] 1) (𝓝 1) := by
  have hm : ∀ᶠ z : ℝ in 𝓝[<] 1, z ∈ Icc 0 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1)),
      self_mem_nhdsWithin (s := Iio (1:ℝ))] with z h₁ h₂
    exact ⟨h₁.le,h₂.le⟩
  have hh := tendsto_integral_filter_of_dominated_convergence (μ := Q) (l := 𝓝[<] (1:ℝ))
    (F := fun z (n : ℕ) => z^n) (f := fun _ => (1:ℝ)) (fun _ => 1)
    (.of_forall fun _ => Measurable.of_discrete.aestronglyMeasurable)
    (hm.mono fun z hz => ae_of_all _ fun n => power_bound hz n) (integrable_const 1)
    (ae_of_all _ fun n => by simpa only [one_pow,id_eq] using
      ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)).pow n))
  unfold G
  simpa only [integral_const,probReal_univ,one_smul] using hh

def start (n b : ℕ) := if n=0 then b else n
def step (z : (ℕ × ℕ) × ℕ) := start z.1.1 z.1.2 - 1 + z.2
noncomputable def output (Q B A : Measure ℕ) : Measure ℕ := ((Q.prod B).prod A).map step

theorem balance (Q B A : Measure ℕ) [IsProbabilityMeasure Q] [IsProbabilityMeasure B]
    [IsProbabilityMeasure A] (hb : ∀ᵐ b ∂B, b ≠ 0) (stat : output Q B A = Q)
    {z : ℝ} (hz : z ∈ Icc 0 1) :
    G Q z * (G A z-z) = Q.real {0}*(1-G B z)*G A z := by
  let f := fun w : ℕ × ℕ => z^(start w.1 w.2-1)
  have hQ : G Q z = (∫ w, f w ∂Q.prod B)*G A z := by
    nth_rw 1 [← stat]
    rw [G,output,integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    simp only [step,pow_add]
    exact integral_prod_mul f (fun n => z^n)
  have hmul : z * (∫ w, f w ∂Q.prod B) = ∫ w : ℕ × ℕ, z^(start w.1 w.2) ∂Q.prod B := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hb] with w hw
    have hn : start w.1 w.2 ≠ 0 := by unfold start; split_ifs with hh; exact hw; exact hh
    change z*z^(start w.1 w.2-1) = _
    rw [←pow_succ',Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
  have inner (n : ℕ) : (∫ b, z^(start n b) ∂B) =
      z^n - ({0} : Set ℕ).indicator (fun _ => 1-G B z) n := by
    by_cases h : n=0
    · simp [start,h,G]
    · simp [start,h]
  rw [integral_prod (fun w : ℕ × ℕ => z^start w.1 w.2) (integral_power _ Measurable.of_discrete hz)] at hmul
  change z * _ = ∫ n, ∫ b, z^(start n b) ∂B ∂Q at hmul
  simp_rw [inner] at hmul
  have hpow : Integrable (fun n : ℕ => z^n) Q := integral_power Q measurable_id hz
  rw [integral_sub hpow
    ((integrable_const _).indicator (measurableSet_singleton _)),integral_indicator_const _ (measurableSet_singleton _)] at hmul
  change z * _ = G Q z - Q.real {0}*(1-G B z) at hmul
  linear_combination -z*hQ - G A z*hmul

theorem service_gap (A : Measure ℕ) [IsProbabilityMeasure A]
    (ha : Integrable (fun n : ℕ => (n:ℝ)) A) (hs : (∫ n : ℕ, (n:ℝ) ∂A) < 1)
    {z : ℝ} (hz : z ∈ Ico 0 1) : z < G A z := by
  have hb (n : ℕ) : 1-(1-z)*n ≤ z^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := mul_le_mul_of_nonneg_right ih hz.1
      rw [pow_succ,Nat.cast_succ]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (1-z))]
  have h := integral_mono ((integrable_const 1).sub (ha.const_mul (1-z)))
    (integral_power A measurable_id ⟨hz.1,hz.2.le⟩) hb
  change (∫ x, 1-(1-z)*(x:ℝ) ∂A) ≤ G A z at h
  rw [integral_sub (integrable_const _) (ha.const_mul _),integral_const_mul] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  exact lt_of_lt_of_le (by nlinarith [mul_pos (sub_pos.mpr hz.2) (sub_pos.mpr hs)]) h

end LeanQueueingTheory.Queue.VacationEmbedded

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integrable
import LeanQueueingTheory.Probability.PoissonMoments

/-! # The M/G/1 chain sampled immediately after departures
When the queue is empty a fresh customer starts the next busy period. In both
cases the new population consists of the old queue minus one (truncated at
zero), together with the arrivals during one service. -/
namespace LeanQueueingTheory.Queue.EmbeddedMG1
open MeasureTheory ProbabilityTheory Set
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def next (Q A : Ω → ℕ) := fun ω => Q ω - 1 + A ω
noncomputable def pgf (Q : Ω → ℕ) (P : Measure Ω) (z : ℝ) := ∫ ω, z^(Q ω) ∂P

structure Equilibrium (Q A : Ω → ℕ) (P : Measure Ω) : Prop where
  q_meas : Measurable Q
  a_meas : Measurable A
  independent : IndepFun Q A P
  stationary : IdentDistrib Q (next Q A) P P

variable {Q A : Ω → ℕ}

theorem idle_probability (h : Equilibrium Q A P)
    (hq : Integrable (fun ω => (Q ω : ℝ)) P) (ha : Integrable (fun ω => (A ω : ℝ)) P) :
    P.real (Q ⁻¹' {0}) = 1 - ∫ ω, (A ω : ℝ) ∂P := by
  let empty := Q ⁻¹' {0}
  have hm : MeasurableSet empty := h.q_meas (measurableSet_singleton 0)
  let ind := empty.indicator (fun _ => (1 : ℝ))
  have hind : Integrable ind P := (integrable_const 1).indicator hm
  have he : (fun ω => ((next Q A ω : ℕ) : ℝ)) = fun ω =>
      ((Q ω : ℝ) - 1 + ind ω) + (A ω : ℝ) := by
    ext ω
    by_cases hz : Q ω = 0
    · simp [next, ind, empty, hz]
    · have hn : 1 ≤ Q ω := Nat.one_le_iff_ne_zero.mpr hz
      simp [next, ind, empty, hz, Nat.cast_sub hn]
  have hh := (h.stationary.comp (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ)))).integral_eq
  change (∫ ω, (Q ω : ℝ) ∂P) = ∫ ω, ((next Q A ω : ℕ) : ℝ) ∂P at hh
  have hq1 : Integrable (fun ω => (Q ω : ℝ) - 1) P := hq.sub (integrable_const 1)
  have hq2 : Integrable (fun ω => (Q ω : ℝ) - 1 + ind ω) P := hq1.add hind
  rw [he, integral_add hq2 ha,
    integral_add hq1 hind, integral_sub hq (integrable_const _)] at hh
  have hd : ∫ ω, ind ω ∂P = P.real empty := integral_indicator_one hm
  rw [hd] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  linarith

private theorem pgf_integrable {Z : Ω → ℕ} (hm : Measurable Z) {z : ℝ} (hz : z ∈ Icc 0 1) :
    Integrable (fun ω => z^(Z ω)) P := by
  apply Integrable.of_bound ((Measurable.of_discrete.comp hm).aestronglyMeasurable) 1
  exact Filter.Eventually.of_forall (fun ω => by
    change ‖z^(Z ω)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz.1 _)]
    exact pow_le_one₀ hz.1 hz.2)

theorem pgf_balance (h : Equilibrium Q A P) {z : ℝ} (hz : z ∈ Icc 0 1) :
    pgf Q P z * (pgf A P z - z) = (1-z) * P.real (Q ⁻¹' {0}) * pgf A P z := by
  let empty := Q ⁻¹' {0}
  have hm : MeasurableSet empty := h.q_meas (measurableSet_singleton 0)
  let B := fun ω => z^(Q ω-1)
  have hB : Integrable B P := pgf_integrable (h.q_meas.sub_const 1) hz
  have hF : Integrable (fun ω => z^(A ω)) P := pgf_integrable h.a_meas hz
  have hi : IndepFun B (fun ω => z^(A ω)) P :=
    h.independent.comp (Measurable.of_discrete (f := fun n : ℕ => z^(n-1))) Measurable.of_discrete
  have hs := (h.stationary.comp (Measurable.of_discrete (f := fun n : ℕ => z^n))).integral_eq
  change pgf Q P z = ∫ ω, z^(Q ω - 1 + A ω) ∂P at hs
  simp_rw [pow_add] at hs
  have hfactor : pgf Q P z = (∫ ω, B ω ∂P) * pgf A P z :=
    hs.trans (hi.integral_mul_eq_mul_integral hB.aestronglyMeasurable hF.aestronglyMeasurable)
  have he (ω : Ω) : z * B ω = z^(Q ω) - empty.indicator (fun _ => 1-z) ω := by
    by_cases hh : Q ω = 0
    · simp [B,empty,hh]
    · have hn : Q ω - 1 + 1 = Q ω := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hh)
      simp [empty,hh,B, ← pow_succ', hn]
  have hdr : z*(∫ ω, B ω ∂P) = pgf Q P z - P.real empty*(1-z) := by
    rw [← integral_const_mul]
    simp_rw [he]
    rw [integral_sub (pgf_integrable h.q_meas hz) ((integrable_const _).indicator hm),
      integral_indicator_const _ hm]
    rfl
  change _ = (1-z) * P.real empty * _
  linear_combination -pgf A P z*hdr - z*hfactor

/-- Pollaczek–Khinchine pgf in terms of the one-service arrival count. -/
theorem pk_pgf (h : Equilibrium Q A P) {z : ℝ} (hz : z ∈ Icc 0 1)
    (hq : Integrable (fun ω => (Q ω : ℝ)) P) (ha : Integrable (fun ω => (A ω : ℝ)) P)
    (hd : pgf A P z ≠ z) :
    pgf Q P z = (1-z)*(1-∫ ω, (A ω : ℝ) ∂P)*pgf A P z/(pgf A P z-z) := by
  apply (eq_div_iff (sub_ne_zero.mpr hd)).mpr
  rw [←idle_probability h hq ha]
  exact pgf_balance h hz

/-- Truncate the two identically distributed populations before subtracting.
Only the difference needs to be integrable, so heavy-tailed equilibrium queues
with infinite mean population are covered. -/
theorem idle_of_finite_arrivals (h : Equilibrium Q A P)
    (ha : Integrable (fun ω => (A ω : ℝ)) P) :
    P.real (Q ⁻¹' {0}) = 1 - ∫ ω, (A ω : ℝ) ∂P := by
  let cut := fun (n k : ℕ) => min k n
  let F := fun n ω => (cut n (next Q A ω) : ℝ) - (cut n (Q ω) : ℝ)
  let Δ := fun ω => (next Q A ω : ℝ) - (Q ω : ℝ)
  have hnext : Measurable (next Q A) := (h.q_meas.sub_const 1).add h.a_meas
  have hi (n : ℕ) (Z : Ω → ℕ) (hZ : Measurable Z) :
      Integrable (fun ω => (cut n (Z ω) : ℝ)) P := by
    apply Integrable.of_bound ((Measurable.of_discrete (f := fun k => (cut n k : ℝ))).comp hZ).aestronglyMeasurable n
    apply ae_of_all
    intro ω
    change ‖((min (Z ω) n : ℕ) : ℝ)‖ ≤ n
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast min_le_right (Z ω) n
  have hzero (n : ℕ) : ∫ ω, F n ω ∂P = 0 := by
    dsimp only [F]
    rw [integral_sub (hi _ _ hnext) (hi _ _ h.q_meas)]
    exact sub_eq_zero.mpr (h.stationary.comp (Measurable.of_discrete (f := fun k => (cut n k : ℝ)))).integral_eq.symm
  have hd : Filter.Tendsto (fun n => ∫ ω, F n ω ∂P) Filter.atTop (nhds (∫ ω, Δ ω ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => (A ω : ℝ)+1)
      (fun n => ((hi n _ hnext).sub (hi n _ h.q_meas)).aestronglyMeasurable) (ha.add (integrable_const 1))
    · intro n
      apply ae_of_all
      intro ω
      change ‖((min (Q ω-1+A ω) n : ℕ) : ℝ) - ((min (Q ω) n : ℕ) : ℝ)‖ ≤ (A ω : ℝ)+1
      rw [Real.norm_eq_abs,abs_le]
      constructor
      · have hh : min (Q ω) n ≤ min (Q ω-1+A ω) n + 1 := by omega
        have hreal : ((min (Q ω) n : ℕ) : ℝ) ≤ ((min (Q ω-1+A ω) n : ℕ) : ℝ) + 1 := by exact_mod_cast hh
        linarith only [hreal, Nat.cast_nonneg (α := ℝ) (A ω)]
      · have hh : min (Q ω-1+A ω) n ≤ min (Q ω) n + (A ω+1) := by omega
        have hreal : ((min (Q ω-1+A ω) n : ℕ) : ℝ) ≤ ((min (Q ω) n : ℕ) : ℝ) + ((A ω : ℝ)+1) := by exact_mod_cast hh
        linarith
    · apply ae_of_all
      intro ω
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop (max (Q ω) (next Q A ω))] with n hn
      change ((next Q A ω : ℕ) : ℝ) - Q ω =
        ((min (next Q A ω) n : ℕ) : ℝ) - ((min (Q ω) n : ℕ) : ℝ)
      rw [min_eq_left ((le_max_left (Q ω) _).trans hn),min_eq_left ((le_max_right _ (next Q A ω)).trans hn)]
  simp_rw [hzero] at hd
  have he : ∫ ω, Δ ω ∂P = 0 := tendsto_nhds_unique hd tendsto_const_nhds
  let B := Q ⁻¹' ({0} : Set ℕ)
  have hm : MeasurableSet B := h.q_meas (measurableSet_singleton _)
  have hid : Δ = fun ω => ((A ω : ℝ)-1) + B.indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    by_cases hz : Q ω = 0
    · simp [Δ,next,B,hz]
    · simp [Δ,next,B,hz,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hz)]
      ring
  have hdiff : Integrable (fun ω => (A ω : ℝ)-1) P := ha.sub (integrable_const 1)
  have hmass : ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real B := integral_indicator_one hm
  rw [hid,integral_add hdiff ((integrable_const _).indicator hm),
    hmass,integral_sub ha (integrable_const 1)] at he
  simp only [integral_const,probReal_univ,one_smul] at he
  change P.real B = _
  linarith

theorem pk_pgf_of_finite_arrivals (h : Equilibrium Q A P) {z : ℝ} (hz : z ∈ Icc 0 1)
    (ha : Integrable (fun ω => (A ω : ℝ)) P) (hd : pgf A P z ≠ z) :
    pgf Q P z = (1-z)*(1-∫ ω, (A ω : ℝ) ∂P)*pgf A P z/(pgf A P z-z) := by
  apply (eq_div_iff (sub_ne_zero.mpr hd)).mpr
  rw [←idle_of_finite_arrivals h ha]
  exact pgf_balance h hz

end LeanQueueingTheory.Queue.EmbeddedMG1

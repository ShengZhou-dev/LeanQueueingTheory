import LeanQueueingTheory.Markov.PhaseRenewal
import LeanQueueingTheory.ContinuousTime.EquilibriumInterval
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Equilibrium age and residual life of a phase renewal (§7.1.5)

A stationary phase row for the restarted generator evolves under the
killed generator with derivative equal to minus the renewal intensity times
the survival of a fresh lifetime. Integration gives the equilibrium CDF.
-/
namespace LeanQueueingTheory.Markov.PhaseType.Representation
open MeasureTheory Matrix NormedSpace Set
open scoped NNReal Matrix.Norms.Operator
variable {I : Type*} [Fintype I] [DecidableEq I] (R : Representation I)

noncomputable def renewalIntensity (p : I → ℝ) := ∑ i, p i * R.exitRate i

theorem stationary_row {p : I → ℝ}
    (bal : ∀ j, ∑ i, p i * R.renewalGenerator i j = 0) (j : I) :
    ∑ i, p i * R.generator i j = -(R.renewalIntensity p * R.initial j) := by
  have h := bal j
  simp only [renewalGenerator, restart, mul_add, Finset.sum_add_distrib, ← mul_assoc,
    ← Finset.sum_mul] at h
  unfold renewalIntensity
  linarith

private noncomputable def rowTotal (p : I → ℝ) (A : Matrix I I ℝ) :=
  ∑ i, p i * ∑ j, A i j

omit [DecidableEq I] in
private theorem rowTotal_mul (p : I → ℝ) (A B : Matrix I I ℝ) :
    rowTotal p (A*B) = rowTotal (p ᵥ* A) B := by
  have rep (v : I → ℝ) (M : Matrix I I ℝ) :
      rowTotal v M = v ⬝ᵥ (M *ᵥ fun _ => 1) := by simp [rowTotal, mulVec,dotProduct]
  rw [rep,rep,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]

private theorem survival_deriv (p : I → ℝ) (u : ℝ) :
    HasDerivAt (fun s : ℝ => rowTotal p (exp (s • R.generator)))
      (rowTotal p (R.generator * exp (u • R.generator))) u := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) R.generator u
  unfold rowTotal
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j

/-- Forward and backward recurrence have the same integrated-tail CDF at
stationary inspection. This identifies that CDF with the PH law started
from the stationary phase vector of the restart chain. -/
theorem equilibrium_cdf (p : I → ℝ≥0) (hp : ∑ i, p i = 1)
    (bal : ∀ j, ∑ i, (p i : ℝ) * R.renewalGenerator i j = 0) (t : ℝ) :
    R.renewalIntensity (fun i => p i) * (∫ u in (0:ℝ)..t, R.survival u) =
      1 - ({ R with initial := p, normalized := hp } : Representation I).survival t := by
  let r := R.renewalIntensity (fun i => p i)
  have slope (u : ℝ) : HasDerivAt (fun s : ℝ => rowTotal (fun i => (p i : ℝ)) (exp (s • R.generator)))
      (-(r * R.survival u)) u := by
    convert R.survival_deriv (fun i => p i) u using 1
    rw [rowTotal_mul]
    simp only [rowTotal,vecMul,dotProduct,survival, R.stationary_row bal, Finset.mul_sum,
      neg_mul, mul_assoc, Finset.sum_neg_distrib, r]
  have cont : Continuous R.survival := continuous_iff_continuousAt.mpr fun u =>
    (R.survival_deriv (fun i => R.initial i) u).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun u _ => slope u) ((continuous_const.mul cont).neg.intervalIntegrable ..)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at h
  have hreal : ∑ i, (p i : ℝ) = 1 := by exact_mod_cast hp
  simp only [zero_smul,exp_zero] at h
  have hzero : rowTotal (fun i => (p i : ℝ)) 1 = 1 := by classical simpa [rowTotal,Matrix.one_apply] using hreal
  rw [hzero] at h
  change r * _ = 1 - rowTotal _ _
  linarith

open ProbabilityTheory Filter ContinuousTime.EquilibriumInterval
open scoped Topology ENNReal

/-- The two actual inspection marginals under length-biased sampling.
Transience is expressed as eventual absorption from the stationary phase mix. -/
theorem inspection_laws (life : Measure ℝ) [IsProbabilityMeasure life]
    (hn : ∀ᵐ x ∂life, 0 ≤ x) (hi : Integrable (fun x : ℝ => x) life) (hm : 0 < ∫ x, x ∂life)
    (tail : ∀ u, 0 ≤ u → life.real (Ioi u) = R.survival u)
    (p : I → ℝ≥0) (hp : ∑ i, p i = 1)
    (bal : ∀ j, ∑ i, (p i : ℝ) * R.renewalGenerator i j = 0)
    (absorbs : Tendsto ({R with initial := p, normalized := hp} : Representation I).survival atTop (𝓝 0)) :
    let phase := ({R with initial := p, normalized := hp} : Representation I)
    R.renewalIntensity (fun i => p i) * (∫ x, x ∂life) = 1 ∧
    ∀ t, 0 ≤ t → cdf ((joint life).map Prod.fst) t = 1-phase.survival t ∧
      cdf ((joint life).map (fun z => z.2-z.1)) t = 1-phase.survival t := by
  let phase : Representation I := {R with initial := p, normalized := hp}
  let m := ∫ x, x ∂life
  let r := R.renewalIntensity (fun i => p i)
  let age := (joint life).map Prod.fst
  let res := (joint life).map (fun z => z.2-z.1)
  let := joint_isProbability life hn hi hm
  let : IsProbabilityMeasure age := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have eqs (t : ℝ) (ht : 0 ≤ t) :
      (r*m) * cdf age t = 1-phase.survival t ∧ cdf res t = cdf age t := by
    have eq := equilibrium_cdfs life hn hi hm t
    have int : (∫⁻ u in Icc 0 t, life (Ioi u)).toReal = ∫ u in (0:ℝ)..t, R.survival u := by
      have measurableTail : Measurable (fun u : ℝ => life (Ioi u)) :=
        Antitone.measurable (fun _ _ h => measure_mono (Ioi_subset_Ioi h))
      rw [← integral_toReal measurableTail.aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _),
        intervalIntegral.integral_of_le ht, ←integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc (fun u hu => tail u hu.1)
    refine ⟨?_,eq.2.trans eq.1.symm⟩
    calc
      _ = r * (∫⁻ u in Icc 0 t, life (Ioi u)).toReal := by
        change r * (∫ x, x ∂life) * cdf ((joint life).map Prod.fst) t = _
        rw [eq.1]; field_simp [hm.ne']
      _ = _ := int ▸ R.equilibrium_cdf p hp bal t
  have l : Tendsto (fun t => (r*m)*cdf age t) atTop (𝓝 (r*m*1)) :=
    tendsto_const_nhds.mul (tendsto_cdf_atTop age)
  have h : r*m = 1 := by
    have e : (fun t => (r*m)*cdf age t) =ᶠ[atTop] (fun t => 1-phase.survival t) :=
      (eventually_ge_atTop 0).mono fun t ht => (eqs t ht).1
    simpa using tendsto_nhds_unique (l.congr' e) (tendsto_const_nhds.sub absorbs)
  refine ⟨h, fun t ht => ?_⟩
  have e := eqs t ht
  rw [h,one_mul] at e
  exact ⟨e.1, e.2.trans e.1⟩

end LeanQueueingTheory.Markov.PhaseType.Representation

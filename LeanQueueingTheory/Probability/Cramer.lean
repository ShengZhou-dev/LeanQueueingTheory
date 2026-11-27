import LeanQueueingTheory.Probability.CramerUpper
import LeanQueueingTheory.Probability.CramerChangeMeasure
import LeanQueueingTheory.Probability.CramerConcentration

/-! # Cramér's large-deviation principle for real sample means (§8.2.1) -/
namespace LeanQueueingTheory.Probability.LargeDeviations.Cramer
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology ENNReal
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem local_lower {B : Set ℝ} {x b : ℝ} (hx : x ∈ interior B)
    (hb : (b:EReal) < -rate id μ x) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (exp (log (1/2)+(n:ℝ)*b)) ≤ prob μ n B := by
  obtain ⟨ε,hε,inc⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨k,t,y,nz,mean,near,cost⟩ := near_tilt hb hε
  let ν := tiltedCut μ k t
  let : NeZero (cut μ k) := ⟨nz⟩
  let : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (cut_integrable μ k t)
  let U := interior B ∩ {z : ℝ | b < cgf id (cut μ k) t - t*z}
  have ho : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const (by fun_prop))
  have ey : (∫ z, z ∂ν) = y := (integral_tilted_mul_self (cut_domain (μ := μ) k t)).trans mean.symm
  have lp : MemLp id 2 ν := memLp_tilted_mul (cut_domain (μ := μ) k t) 2
  have lc := concentrate lp ho (ey ▸ (show y ∈ U from ⟨inc (by simpa [Metric.mem_ball,Real.dist_eq] using near),cost⟩))
  filter_upwards [lc] with n hn
  have h := hn.trans (change_bound k t nz n ho.measurableSet (fun _ (hz : _ ∈ U) => hz.2.le))
  have incl : prob μ n U ≤ prob μ n B := measure_mono (Set.preimage_mono (fun _ hz => interior_subset hz.1))
  calc
    _ = ENNReal.ofReal (exp ((n:ℝ)*b))*ENNReal.ofReal (1/2) := by
      rw [exp_add,Real.exp_log (by norm_num : (0:ℝ)<1/2),←ENNReal.ofReal_mul (exp_pos _).le,mul_comm]
    _ ≤ ENNReal.ofReal (exp ((n:ℝ)*b))*(ENNReal.ofReal (exp (-(n:ℝ)*b))*prob μ n U) := by gcongr
    _ = prob μ n U := by rw [←mul_assoc,←ENNReal.ofReal_mul (exp_pos _).le,←Real.exp_add]; simp
    _ ≤ _ := incl

theorem open_lower (B : Set ℝ) :
    -(⨅ x : interior B, rate id μ x) ≤ liminf (fun n : ℕ => logScale (prob μ n B) n) atTop := by
  rw [EReal.neg_le]
  apply le_iInf
  intro x
  rw [EReal.neg_le]
  by_contra! h
  obtain ⟨b,lo,hi⟩ := EReal.exists_between_coe_real h
  exact (not_lt_of_ge (logScale_liminf tendsto_natCast_atTop_atTop (local_lower x.property hi))) lo

/-- The lower bound uses the interior and the upper bound the closure. Zero
probabilities and infinite rate-function values are interpreted in EReal. -/
theorem sample_mean_ldp (B : Set ℝ) :
    let f := fun n : ℕ => logScale (prob μ n B) n;
    -(⨅ x : interior B, rate id μ x) ≤ liminf f atTop ∧
    liminf f atTop ≤ limsup f atTop ∧ limsup f atTop ≤ -(⨅ x : closure B, rate id μ x) :=
  ⟨open_lower B,liminf_le_limsup,closed_upper B⟩

/-- The same bounds for the observed sample means of an iid stream. -/
theorem iid_ldp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (law : ∀ i, HasLaw (X i) μ P) (ind : iIndepFun X P) {B : Set ℝ} (hB : MeasurableSet B) :
    let f := fun n : ℕ => logScale (P {ω | average n (fun i => X i ω) ∈ B}) n;
    -(⨅ x : interior B, rate id μ x) ≤ liminf f atTop ∧
    liminf f atTop ≤ limsup f atTop ∧ limsup f atTop ≤ -(⨅ x : closure B, rate id μ x) := by
  have eq (n : ℕ) := prob_iid (X := fun i : Fin n => X i) (fun i => law i)
    (ind.precomp Fin.val_injective) hB
  simpa only [eq] using sample_mean_ldp (μ := μ) B

end
end LeanQueueingTheory.Probability.LargeDeviations.Cramer

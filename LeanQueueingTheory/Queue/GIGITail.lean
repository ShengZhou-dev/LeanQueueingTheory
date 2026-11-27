import LeanQueueingTheory.Queue.StationaryOverflow

/-! # Stationary GI/GI/1 waiting-time exponents (§8.2.3)

Each customer has an independent service requirement and following
interarrival gap. The doubly infinite marked iid sequence determines the
stationary Lindley waiting times of the actual customers.
-/
namespace LeanQueueingTheory.Queue.GIGITail
open MeasureTheory ProbabilityTheory Filter Set Real
open LeanQueueingTheory.Probability.LargeDeviations BackwardWorkload
open scoped Topology ENNReal NNReal
noncomputable section

abbrev Mark := ℝ≥0 × ℝ≥0
abbrev service (z : Mark) : ℝ := z.1
abbrev gap (z : Mark) : ℝ := z.2
def net (z : Mark) : ℝ := service z - gap z
@[fun_prop] theorem measurable_net : Measurable net := by unfold net; fun_prop
def netLaw (V U : Measure ℝ≥0) := (V.prod U).map net
abbrev traffic (V U : Measure ℝ≥0) [IsProbabilityMeasure V] [IsProbabilityMeasure U] :=
  Measure.infinitePi (fun _ : ℤ => V.prod U)
def increments (u : ℤ → Mark) (i : ℤ) := net (u i)
def wait (k : ℤ) (u : ℤ → Mark) := level 0 k (increments u)
@[fun_prop] theorem measurable_inc : Measurable increments := by unfold increments; fun_prop
@[fun_prop] theorem measurable_wait (k : ℤ) : Measurable (wait k) :=
  (measurable_level 0 k).comp measurable_inc

variable {V U : Measure ℝ≥0} [IsProbabilityMeasure V] [IsProbabilityMeasure U]
instance : IsProbabilityMeasure (netLaw V U) := Measure.isProbabilityMeasure_map measurable_net.aemeasurable

theorem input_law : MeasurePreserving increments (traffic V U) (paths (netLaw V U)) :=
  ⟨measurable_inc,Measure.infinitePi_map_pi _ (f := fun _ => net) (fun _ => measurable_net)⟩

def clockMean (V : Measure ℝ≥0) : ℝ := ∫ z, (z:ℝ) ∂V
def clockCGF (V : Measure ℝ≥0) (t : ℝ) := cgf (fun z : ℝ≥0 => (z:ℝ)) V t

theorem net_first (hv : Integrable (fun z : ℝ≥0 => (z:ℝ)) V) (hu : Integrable (fun z : ℝ≥0 => (z:ℝ)) U) :
    Integrable id (netLaw V U) ∧ (∫ z, z ∂netLaw V U) = clockMean V-clockMean U := by
  have iv := hv.comp_fst (ν := U)
  have iu := hu.comp_snd (μ := V)
  constructor
  · rw [netLaw,integrable_map_measure (by fun_prop) measurable_net.aemeasurable]
    exact iv.sub iu
  · rw [netLaw,integral_map measurable_net.aemeasurable (by fun_prop)]
    unfold net clockMean
    rw [integral_sub iv iu,integral_fun_fst,integral_fun_snd]; simp

theorem mgf_net (t : ℝ) : mgf id (netLaw V U) t =
    mgf (fun z : ℝ≥0 => (z:ℝ)) V t * mgf (fun z : ℝ≥0 => (z:ℝ)) U (-t) := by
  rw [mgf,netLaw,integral_map measurable_net.aemeasurable (by fun_prop)]
  change (∫ z : Mark, exp (t*((z.1:ℝ)-(z.2:ℝ))) ∂V.prod U) = _
  simp only [mul_sub,Real.exp_sub,div_eq_mul_inv]
  exact integral_prod_mul (fun z : ℝ≥0 => exp (t*(z:ℝ))) (fun z : ℝ≥0 => (exp (t*(z:ℝ)))⁻¹) |>.trans (by simp [mgf,neg_mul,Real.exp_neg])

theorem gap_exp {t : ℝ} (ht : 0 ≤ t) : Integrable (fun z : ℝ≥0 => exp (-t*(z:ℝ))) U := by
  apply Integrable.of_bound (by fun_prop) 1
  exact ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) z.coe_nonneg

/-- The feasible set uses the actual moment domain at the positive tilt. -/
theorem feasible_net (t : ℝ) : Feasible (netLaw V U) 0 t ↔
    0 < t ∧ Integrable (fun z : ℝ≥0 => exp (t*(z:ℝ))) V ∧ clockCGF V t + clockCGF U (-t) < 0 := by
  have step (ht : 0 < t) := mgf_pos (gap_exp (U := U) ht.le)
  constructor
  · rintro ⟨ht,hi,h⟩
    have pos := mgf_pos (X := id) hi
    rw [mgf_net] at pos
    have p := pos_of_mul_pos_left pos (step ht).le
    refine ⟨ht,mgf_pos_iff.mp p,?_⟩
    simpa only [clockCGF,cgf,mgf_net,Real.log_mul p.ne' (step ht).ne',mul_zero] using h
  · rintro ⟨ht,hi,h⟩
    have p := mgf_pos hi
    have p' := step ht
    exact ⟨ht,mgf_pos_iff.mp ((mgf_net (V := V) (U := U) t).symm ▸ mul_pos p p'),
      by simpa only [clockCGF,cgf,mgf_net,Real.log_mul p.ne' p'.ne',mul_zero] using h⟩

theorem lindley (hv : Integrable (fun z : ℝ≥0 => (z:ℝ)) V) (hu : Integrable (fun z : ℝ≥0 => (z:ℝ)) U)
    (stable : clockMean V < clockMean U) (k : ℤ) :
    ∀ᵐ u ∂traffic V U, wait (k+1) u = max 0 (wait k u + service (u k)-gap (u k)) := by
  obtain ⟨hi,mean⟩ := net_first hv hu
  have h := recursion hi (mean.trans_lt (sub_neg.mpr stable)) k
  filter_upwards [input_law.quasiMeasurePreserving.ae h] with u e
  simpa [wait,increments,net,sub_eq_add_neg,add_assoc] using e

theorem wait_stationary (j : ℤ) :
    (traffic V U).map (fun u k => wait (k+j) u) = (traffic V U).map (fun u k => wait k u) := by
  have mp := input_law (V := V) (U := U)
  have eq (j : ℤ) : (traffic V U).map (fun u k => wait (k+j) u) =
      (paths (netLaw V U)).map (fun u k => level 0 (k+j) u) := by
    rw [←mp.map_eq,Measure.map_map (by fun_prop) mp.measurable]; rfl
  have z := eq 0
  simp only [add_zero] at z
  exact (eq j).trans ((stationary (μ := netLaw V U) 0 j).trans z.symm)

/-- Theorem 8.3 for GI/GI/1, including domain endpoints where a positive
root equation has no solution. The coefficient's tilt set is `feasible_net`. -/
theorem waiting_exponent (hv : Integrable (fun z : ℝ≥0 => (z:ℝ)) V) (hu : Integrable (fun z : ℝ≥0 => (z:ℝ)) U)
    (stable : clockMean V < clockMean U) (k : ℤ) :
    Tendsto (fun q : ℝ => logScale (traffic V U {u | q ≤ wait k u}) q) atTop (𝓝 (-adjustment (netLaw V U) 0)) := by
  obtain ⟨hi,mean⟩ := net_first hv hu
  apply (stationary_exponent hi (mean.trans_lt (sub_neg.mpr stable)) k).congr
  intro q
  exact congrArg (fun p => logScale p q) (input_law.measure_preimage
    ((measurableSet_le measurable_const (measurable_level 0 k)).nullMeasurableSet)).symm

end
end LeanQueueingTheory.Queue.GIGITail

import LeanQueueingTheory.Queue.PrioritySnapshot

/-! # Kleinrock's conservation law for general nonpreemptive service orders

All waiting customers contribute their full service requirement; the customer
in service contributes only its residual. The total evolves by the same
arrival recursion for every nonidling order. No priority mean equations
are needed for the conserved sum.
-/
namespace LeanQueueingTheory.Queue.Priority
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

namespace Records
variable (C : Records P ι)
def Mixture (classes : Finset ι) (r : ℝ≥0) (B : Measure ℝ≥0) :=
  (r:ℝ≥0∞) • B=∑ i ∈ classes,(C.rate i:ℝ≥0∞) • C.service i

theorem mixture_moment {classes : Finset ι} {r : ℝ≥0} {B : Measure ℝ≥0} (mix : C.Mixture classes r B)
    (f : ℝ≥0 → ℝ≥0∞) :
    (r:ℝ≥0∞)*(∫⁻ x,f x ∂B)=∑ i ∈ classes,(C.rate i:ℝ≥0∞)*(∫⁻ x,f x ∂C.service i) := by
  have eq:=congrArg (fun U : Measure ℝ≥0 => ∫⁻ x,f x ∂U) mix
  simpa only [lintegral_smul_measure,smul_eq_mul,lintegral_finsetSum_measure] using eq

theorem mixture_real {classes : Finset ι} {r : ℝ≥0} {B : Measure ℝ≥0} (mix : C.Mixture classes r B)
    (hm : Integrable (fun x : ℝ≥0 => (x:ℝ)) B) (h2 : Integrable (fun x : ℝ≥0 => (x:ℝ)^2) B) :
    (r:ℝ)*moment B=∑ i ∈ classes,C.intensity i ∧ (r:ℝ)*(secondMoment B/2)=C.residual classes := by
  have first := C.mixture_moment mix (fun x : ℝ≥0 => (x:ℝ≥0∞))
  have second := C.mixture_moment mix (fun x : ℝ≥0 => ENNReal.ofReal ((x:ℝ)^2/2))
  change (r:ℝ≥0∞)*massMean B=∑ i ∈ classes,(C.rate i:ℝ≥0∞)*massMean (C.service i) at first
  change (r:ℝ≥0∞)*halfSquare B=∑ i ∈ classes,(C.rate i:ℝ≥0∞)*halfSquare (C.service i) at second
  have m : massMean B≠⊤ := by
    have eq:=ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ fun x => x.coe_nonneg)
    simpa only [massMean,ENNReal.ofReal_coe_nnreal] using eq.symm.trans_ne ENNReal.ofReal_ne_top
  have h : halfSquare B≠⊤ := (ofReal_integral_eq_lintegral_ofReal (h2.div_const 2) (ae_of_all _ (fun x => by positivity))).symm.trans_ne ENNReal.ofReal_ne_top
  have fm:=ENNReal.sum_ne_top.mp (first.symm.trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top m))
  have fh:=ENNReal.sum_ne_top.mp (second.symm.trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top h))
  constructor
  · simpa only [ENNReal.toReal_sum fm,ENNReal.toReal_mul,ENNReal.coe_toReal,massMean_real,intensity] using congrArg ENNReal.toReal first
  · simpa only [ENNReal.toReal_sum fh,ENNReal.toReal_mul,ENNReal.coe_toReal,halfSquare_real,residual] using congrArg ENNReal.toReal second

theorem conserved_wait (classes : Finset ι) (W B : Measure ℝ≥0) [IsProbabilityMeasure W] [IsProbabilityMeasure B]
    (r : ℝ≥0) (hr : 0<r) (mix : C.Mixture classes r B)
    (snapshot : HasLaw (C.ahead classes classes) (W.map ((↑) : ℝ≥0 → ℝ≥0∞)) P)
    (epoch : PoissonDrain.Invariant W B r)
    (hm : Integrable (fun x : ℝ≥0 => (x:ℝ)) B) (h2 : Integrable (fun x : ℝ≥0 => (x:ℝ)^2) B)
    (stable : (∑ i ∈ classes,C.intensity i)<1) (active : 0<(∑ i ∈ classes,C.intensity i)) :
    (∑ i ∈ classes,C.intensity i*moment (C.wait i))/(∑ i ∈ classes,C.intensity i)=
      C.residual classes/(1-∑ i ∈ classes,C.intensity i) := by
  obtain ⟨mean,second⟩:=C.mixture_real mix hm h2
  obtain ⟨int,pk⟩:=PoissonDrain.workload_mean W B (NNReal.coe_pos.mpr hr) epoch hm h2 (mean ▸ stable)
  have ledger := C.ahead_real classes classes W snapshot int
  change moment W=(r:ℝ)*secondMoment B/(2*(1-(r:ℝ)*moment B)) at pk
  rw [mean] at pk
  have pk' : moment W=C.residual classes/(1-∑ i ∈ classes,C.intensity i) := by
    rw [←second,pk]; field_simp [(sub_pos.mpr stable).ne']
  rw [pk'] at ledger
  field_simp [(sub_pos.mpr stable).ne',active.ne'] at ledger ⊢
  linarith only [ledger]

end Records
end LeanQueueingTheory.Queue.Priority

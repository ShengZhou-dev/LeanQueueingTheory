import LeanQueueingTheory.Queue.RenewalCrossings
import LeanQueueingTheory.Queue.RenewalWait

/-! # Calendar probabilities from a stationary GI/M/s arrival cycle

Each renewal interval contributes its actual expected occupation time. Dividing
the intensity of this occupation measure by the mean gap produces a probability
law, including the mass at zero.
-/
namespace LeanQueueingTheory.Queue.RenewalServers
open MeasureTheory ProbabilityTheory Set Markov Probability Probability.Randomization
open scoped NNReal ENNReal
variable (s : ℕ) (hs : 0 < s) (g : ℝ≥0) (A : Measure ℝ≥0) (q : Measure ℕ)

noncomputable def occupation : Measure ℕ :=
  Measure.sum fun j : ℕ => (∫⁻ i,sojourn s hs g A i {j} ∂q) • Measure.dirac j

theorem occupation_atom (j : ℕ) : occupation s hs g A q {j}=∫⁻ i,sojourn s hs g A i {j} ∂q :=
  Measure.sum_smul_dirac_singleton

private theorem sojourn_total (i : ℕ) :
    ∑' j : ℕ,sojourn s hs g A i {j}=∫⁻ t : ℝ≥0,(t:ℝ≥0∞) ∂A := by
  let K:=proposal s hs
  let F (j : ℕ) (u : ℝ) := Uniformization.transition K g u.toNNReal (i+1) {j}
  have meas (j : ℕ) : Measurable (F j) :=
    Uniformization.measurable_transition g K (i+1) {j}
  have intervals (j : ℕ) : Measurable (fun t : ℝ≥0 => ∫⁻ u : ℝ in Ioc 0 (t:ℝ),F j u) :=
    Monotone.measurable (fun _ _ le => lintegral_mono_set (Ioc_subset_Ioc_right le))
  change (∑' j : ℕ,∫⁻ t : ℝ≥0,∫⁻ u : ℝ in Ioc 0 (t:ℝ),F j u ∂volume ∂A)=_
  rw [←lintegral_tsum (fun j => (intervals j).aemeasurable)]
  apply lintegral_congr; intro t
  rw [←lintegral_tsum (fun j => (meas j).aemeasurable)]
  have sum (u : ℝ) : ∑' j : ℕ,F j u=1 := by
    change (∑' j : ℕ,(Uniformization.transition K g u.toNNReal (i+1)) {j})=1
    let : IsProbabilityMeasure (Uniformization.transition K g u.toNNReal (i+1)) :=
      inferInstanceAs (IsProbabilityMeasure (Uniformization.mix (proposal s hs) (Poisson.countLaw g u.toNNReal) (i+1)))
    simpa using (lintegral_countable' (μ := Uniformization.transition K g u.toNNReal (i+1)) (fun _ => (1:ℝ≥0∞))).symm
  simp [sum,Real.volume_Ioc]

theorem occupation_total [IsProbabilityMeasure q] :
    occupation s hs g A q univ=∫⁻ t : ℝ≥0,(t:ℝ≥0∞) ∂A := by
  rw [occupation,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [←lintegral_tsum (fun _ => Measurable.of_discrete.aemeasurable)]
  simp [sojourn_total]

noncomputable def calendar : Measure ℕ :=
  (∫⁻ t : ℝ≥0,(t:ℝ≥0∞) ∂A)⁻¹ • occupation s hs g A q

theorem calendar_probability [IsProbabilityMeasure q] (hi : Integrable (fun t : ℝ≥0 => (t:ℝ)) A)
    (hp : 0 < ∫ t : ℝ≥0,(t:ℝ) ∂A) : IsProbabilityMeasure (calendar s hs g A q) := by
  constructor
  rw [calendar,Measure.smul_apply,occupation_total,smul_eq_mul]
  have e:=ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t => t.coe_nonneg)
  simp only [ENNReal.ofReal_coe_nnreal] at e
  rw [←e,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]

theorem calendar_level (μ : ℝ≥0) [IsProbabilityMeasure A] [IsProbabilityMeasure q]
    (inv : (atArrival s hs (arrivals ((s:ℝ≥0)*μ) ∘ₘ A)).Invariant q) (j : ℕ) :
    let rate := ((min (j+1) s:ℕ):ℝ≥0∞)*μ
    rate*calendar s hs ((s:ℝ≥0)*μ) A q {j+1}=q {j}/(∫⁻ t : ℝ≥0,(t:ℝ≥0∞) ∂A) := by
  intro rate
  rw [calendar,Measure.smul_apply,smul_eq_mul,occupation_atom,ENNReal.div_eq_inv_mul,mul_left_comm]
  rw [show rate*(∫⁻ i,sojourn s hs ((s:ℝ≥0)*μ) A i {j+1} ∂q)=q {j} from calendar_flux s hs μ A q inv j]

end LeanQueueingTheory.Queue.RenewalServers

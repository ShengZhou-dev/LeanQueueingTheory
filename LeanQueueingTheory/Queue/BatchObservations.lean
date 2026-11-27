import LeanQueueingTheory.ContinuousTime.TransitionWindow
import LeanQueueingTheory.Queue.BatchCounts

/-! # Time and departure sampling in queues with batch arrivals

The transition intensity splits into independent batch arrivals and individual
service completions. Equal endpoint laws give its equal marginals by the
finite-window telescoping theorem. Normalization gives the customer throughput
and the generating-function relation (6.5.29).
-/
namespace LeanQueueingTheory.Queue.BatchWaiting
open MeasureTheory ProbabilityTheory Set Filter VacationEmbedded ContinuousTime
open scoped NNReal Topology MeasureTheory
variable (P Q C : Measure ℕ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure C]
variable (r d : ℝ≥0)

noncomputable def arrivalEdges := (P.prod C).map (fun z : ℕ × ℕ => (z.1,z.1+z.2))
noncomputable def departureEdges := Q.map (fun j => (j+1,j))
noncomputable def edges := r • arrivalEdges P C + d • departureEdges Q

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure C] in
/-- An observation window whose endpoints agree in law yields the
stationarity equation for the measured arrival and departure events. -/
theorem stationary_edges {Ω : Type*} [MeasurableSpace Ω] (M : Measure Ω) [IsProbabilityMeasure M]
    (x : Ω → ℕ → ℕ) (k : Ω → ℕ) (hx : ∀ i, Measurable (fun w => x w i)) (hk : Measurable k)
    {μ : Measure ℕ} (hs : HasLaw (fun w => x w 0) μ M) (he : HasLaw (fun w => x w (k w)) μ M)
    (sampling : TransitionWindow.events M x k = edges P Q C r d) :
    (edges P Q C r d).fst = (edges P Q C r d).snd := by
  rw [←sampling]; exact TransitionWindow.balance M x k hx hk hs he

theorem flow_pgf (h : (edges P Q C r d).fst = (edges P Q C r d).snd) {z : ℝ} (hz : z ∈ Icc 0 1) :
    (d:ℝ)*(1-z)*G Q z = (r:ℝ)*(1-G C z)*G P z := by
  have e := congrArg (fun M : Measure ℕ => ∫ n, z^n ∂M) h
  change (∫ n, z^n ∂(edges P Q C r d).map Prod.fst) = ∫ n, z^n ∂(edges P Q C r d).map Prod.snd at e
  rw [integral_map measurable_fst.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable Measurable.of_discrete.aestronglyMeasurable] at e
  let : IsFiniteMeasure (arrivalEdges P C) := by unfold arrivalEdges; infer_instance
  let : IsFiniteMeasure (departureEdges Q) := by unfold departureEdges; infer_instance
  have integ (f : ℕ × ℕ → ℕ) (M : Measure (ℕ×ℕ)) [IsFiniteMeasure M] : Integrable (fun w => z^(f w)) M :=
    integral_power M Measurable.of_discrete hz
  rw [edges,integral_add_measure (integ Prod.fst _).smul_measure_nnreal (integ Prod.fst _).smul_measure_nnreal,
    integral_add_measure (integ Prod.snd _).smul_measure_nnreal (integ Prod.snd _).smul_measure_nnreal] at e
  simp only [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,arrivalEdges,departureEdges,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    pow_succ,pow_add,integral_mul_const,integral_prod_mul,integral_fun_fst,probReal_univ,one_mul] at e
  change (r:ℝ)*G P z+d*(G Q z*z) = r*(G P z*G C z)+d*G Q z at e
  linear_combination -e

theorem customer_throughput (h : (edges P Q C r d).fst = (edges P Q C r d).snd)
    (hc : Integrable (fun n : ℕ => (n:ℝ)) C) : (d:ℝ) = r*sizeMean C := by
  have l := (G_limit Q).const_mul (d:ℝ)
  have w := ((mean_slope C hc).mul (G_limit P)).const_mul (r:ℝ)
  have goal := tendsto_nhds_unique_of_eventuallyEq l w (by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1)),
      self_mem_nhdsWithin (s := Iio (1:ℝ))] with z ha hb
    change z<1 at hb
    have e := flow_pgf P Q C r d h (z := z) ⟨ha.le,hb.le⟩
    field_simp [(sub_pos.mpr hb).ne']
    linear_combination e)
  simpa [sizeMean] using goal

theorem departure_pgf (h : (edges P Q C r d).fst = (edges P Q C r d).snd) (hr : 0<r)
    (hc : Integrable (fun n : ℕ => (n:ℝ)) C) (hg : 0<sizeMean C) {z : ℝ} (hz : z ∈ Icc 0 1) :
    G Q z = G P z*G (VacationBacklog.extra C) z := by
  let := VacationBacklog.probability C hc hg
  rcases hz.2.eq_or_lt with he | lt
  · rw [he]; simp [G]
  have eq := flow_pgf P Q C r d h hz
  rw [customer_throughput P Q C r d h hc] at eq
  have e := VacationBacklog.pgf C hc hg hz
  change (1-z)*(G (VacationBacklog.extra C) z*sizeMean C) = 1-G C z at e
  rw [←e] at eq
  apply mul_left_cancel₀ (mul_pos (mul_pos (show 0<(r:ℝ) from hr) hg) (sub_pos.mpr lt)).ne'
  linear_combination eq

/-- The post-departure population is distributed as the time population
plus an independent size-biased position in a batch. -/
theorem departure_law (h : (edges P Q C r d).fst = (edges P Q C r d).snd) (hr : 0<r)
    (hc : Integrable (fun n : ℕ => (n:ℝ)) C) (hg : 0<sizeMean C) :
    Q = P ∗ VacationBacklog.extra C := by
  let := VacationBacklog.probability C hc hg
  apply Probability.pgf_ext
  intro z hz
  rw [Measure.conv,integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simp only [pow_add]
  rw [integral_prod_mul (fun n : ℕ => z^n) (fun n : ℕ => z^n)]
  exact departure_pgf P Q C r d h hr hc hg hz

end LeanQueueingTheory.Queue.BatchWaiting

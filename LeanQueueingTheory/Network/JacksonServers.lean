import LeanQueueingTheory.Network.JacksonServerMarks
import LeanQueueingTheory.Markov.LabeledProposals
import LeanQueueingTheory.Markov.DrivenPath
import LeanQueueingTheory.ContinuousTime.PoissonMarks

/-! # The Jackson population path driven by its individual server clocks -/
namespace LeanQueueingTheory.Network.Jackson.Servers
open MeasureTheory ProbabilityTheory Markov ContinuousTime
open LeanQueueingTheory.Probability Categorical
open scoped NNReal ENNReal BoundedEvents
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (R : Routing I) (e v : I → ℝ≥0) (s : I → ℕ)

private theorem ext_some {J : Type*} [Fintype J] (p q : PMF (Option J))
    (h : ∀ j, p (some j)=q (some j)) : p=q := by
  classical
  have norm (d : PMF (Option J)) : (d none).toReal + ∑ j, (d (some j)).toReal = 1 := by
    have hs := d.tsum_coe
    rw [tsum_fintype,Fintype.sum_option] at hs
    have r := congrArg ENNReal.toReal hs
    rw [ENNReal.toReal_add (d.apply_ne_top _) (ENNReal.sum_ne_top.mpr fun _ _ => d.apply_ne_top _),
      ENNReal.toReal_sum (fun _ _ => d.apply_ne_top _),ENNReal.toReal_one] at r
    exact r
  ext (_|j)
  · have eq := norm p
    simp_rw [h] at eq
    exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top _) (q.apply_ne_top _)).mp
      (by linarith [norm q])
  · exact h j

theorem labels (n : I → ℕ) :
    (marked R e v s).map (select n) = (events R e v s).labels n := by
  apply ext_some
  intro l
  let J := events R e v s
  apply (ENNReal.mul_left_inj (ENNReal.coe_ne_zero.mpr J.positive.ne') ENNReal.coe_ne_top).mp
  rw [show ((marked R e v s).map (select n)) (some l) * (J.speed:ℝ≥0∞) =
    (J.rate n l:ℝ≥0∞) from scaled_label R e v s n l]
  change (J.rate n l : ℝ≥0∞) = ((J.rate n l/J.speed:ℝ≥0):ℝ≥0∞)*(J.speed:ℝ≥0∞)
  rw [←ENNReal.coe_mul,div_mul_cancel₀ _ J.positive.ne']

def next (n : I → ℕ) (m : Mark s) := (select n m).elim n (move n)



theorem row (n : I → ℕ) : HasLaw (next s n) ((events R e v s).kernel n) (marked R e v s).toMeasure := by
  let J := events R e v s
  have f : next s n = J.target n ∘ select n := by
    funext m; cases h : select n m <;> simp [next,h,BoundedEvents.target,J,events]
  refine ⟨Measurable.of_discrete.aemeasurable,?_⟩
  rw [PMF.toMeasure_map _ _ Measurable.of_discrete,f,←PMF.map_comp,labels]
  rfl

def sources (w : ℕ → Mark s) (k : ℕ) := (w k).1

theorem source_stream : MeasurePreserving (sources s) (marks (marked R e v s))
    (marks ((proposals R e v s).labels ())) := by
  have hm : Measurable (sources s) := measurable_pi_iff.mpr fun k => measurable_fst.comp (measurable_pi_apply k)
  refine ⟨hm,?_⟩
  change (Measure.infinitePi _).map (fun (w : ℕ → Mark s) k => (w k).1) = Measure.infinitePi _
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_fst)]
  simp only [PMF.toMeasure_map _ _ measurable_fst,source_law]

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (N : CountPath Ω) (clock : IsPoissonProcess N (proposals R e v s).speed P)

def sourceClock (c : Option (Source s)) (t : ℝ≥0) (z : Ω × (ℕ → Mark s)) :=
  CategoricalClocks.stream N c t (z.1,sources s z.2)

include clock in
theorem clocks (c : Option (Source s)) : IsPoissonProcess (sourceClock s N c)
    ((proposals R e v s).intensity () c) (P.prod (marks (marked R e v s))) := by
  let J := proposals R e v s
  have par : parameter (J.labels ()) J.speed c = J.intensity () c := by
    change J.speed * ((↑(J.intensity () c/J.speed) : ℝ≥0∞).toNNReal) = _
    rw [ENNReal.toNNReal_coe,mul_comm,div_mul_cancel₀ _ J.positive.ne']
  rw [←par]
  exact (CategoricalClocks.processes (J.labels ()) N clock c).pullback
    ((MeasurePreserving.id P).prod (source_stream R e v s))

include clock in
theorem independent_clocks : iIndepFun (fun c z t => sourceClock s N c t z)
    (P.prod (marks (marked R e v s))) := by
  let J := proposals R e v s
  let Q := P.prod (marks (J.labels ()))
  let X := fun c (z : Ω × (ℕ → Option (Source s))) t => CategoricalClocks.stream N c t z
  have each (c) : HasLaw (X c) (Q.map (X c)) Q :=
    ⟨(measurable_pi_iff.mpr fun t => CategoricalClocks.measurable_stream N clock c t).aemeasurable,rfl⟩
  have joint := (CategoricalClocks.independent (J.labels ()) N clock).hasLaw_pi each
  have mp := (MeasurePreserving.id P).prod (source_stream R e v s)
  exact (iIndepFun_iff_hasLaw_pi_pi (fun c => (each c).comp mp.hasLaw)).mpr (joint.comp mp.hasLaw)

include clock in
theorem population_grid (t : ℕ → ℝ≥0) (ht : Monotone t) (h0 : t 0=0) (n : I → ℕ) (D : List (Set (I → ℕ))) :
    (P.prod (marks (marked R e v s))) {z | ∀ j (h : j<D.length),
      MarkedChain.after (next s) (N (t (j+1)) z.1) n z.2 ∈ D[j]} =
      Uniformization.cylinderProbability (events R e v s).kernel
        (fun j => Poisson.countLaw (events R e v s).speed (t (j+1)-t j)) n D :=
  MarkedChain.driven_grid (next s) (fun _ => Measurable.of_discrete) _ _ (row R e v s) P clock t ht h0 n D

end LeanQueueingTheory.Network.Jackson.Servers

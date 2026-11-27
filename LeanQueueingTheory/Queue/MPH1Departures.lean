import LeanQueueingTheory.Queue.MPH1Rate
import LeanQueueingTheory.Queue.SkipFreeFlux

/-! # Calendar-time stationarity identifies the departure sampling constant -/
namespace LeanQueueingTheory.Queue.PhaseDepartures
open MeasureTheory ProbabilityTheory Set Markov Markov.PhaseType
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

open Classical in
/-- At a proposal the first interval of marks represents phase-dependent
completion. The last interval represents external arrivals. Internal phase
moves and unused proposals preserve population. -/
noncomputable def nextLength (e : I → ℝ≥0) (a c : ℝ≥0) (z : (ℕ×I)×ℝ) :=
  if z.2 ∈ Ioc ((c:ℝ)-a) c then z.1.1+1
  else if z ∈ completes e then z.1.1-1 else z.1.1

variable (π : Measure (ℕ×I)) [IsProbabilityMeasure π] (e : I → ℝ≥0) (a c : ℝ≥0)
noncomputable def proposalMeasure := π.prod (volume.restrict (Ioc (0:ℝ) c))

instance : IsFiniteMeasure (proposalMeasure π c) :=
  inferInstanceAs (IsFiniteMeasure (π.prod (volume.restrict _)))

theorem completion_intensity (bounds : ∀ i, (a:ℝ)+e i ≤ c) (ca : a ≤ c)
    (stationary : (proposalMeasure π c).map (fun z => z.1.1) =
      (proposalMeasure π c).map (nextLength e a c)) :
    (π.prod volume) (completes e) = (a:ℝ≥0∞) := by
  classical
  let arrival : Set ((ℕ×I)×ℝ) := Prod.snd ⁻¹' Ioc ((c:ℝ)-a) c
  have ma : MeasurableSet arrival := measurable_snd measurableSet_Ioc
  have md : MeasurableSet (completes e) := mark_meas e
  have dis : Disjoint arrival (completes e) := by
    apply disjoint_left.mpr
    intro z hz h
    change (c:ℝ)-a<z.2 ∧ z.2≤c at hz
    have le := h.2.2
    linarith [bounds z.1.2]
  have hnext : Measurable (nextLength e a c) :=
    Measurable.ite ma ((measurable_fst.comp measurable_fst).add_const 1)
      (Measurable.ite md ((measurable_fst.comp measurable_fst).sub_const 1) (measurable_fst.comp measurable_fst))
  have skip (z) : z.1.1 ≤ nextLength e a c z+1 ∧ nextLength e a c z ≤ z.1.1+1 := by
    unfold nextLength; split_ifs <;> omega
  have he := skip_free_flux (proposalMeasure π c) (fun z => z.1.1) _ (measurable_fst.comp measurable_fst) hnext stationary skip
  have up : {z | z.1.1 < nextLength e a c z} = arrival := by
    ext z
    simp only [mem_ofPred_eq,nextLength,arrival,mem_preimage]
    by_cases h : z.2 ∈ Ioc ((c:ℝ)-a) c
    · rw [if_pos h]; exact iff_of_true (Nat.lt_succ_self _) h
    · rw [if_neg h]; apply iff_of_false _ h; split <;> omega
  have dn : {z | nextLength e a c z < z.1.1} = completes e := by
    ext z
    simp only [mem_ofPred_eq,nextLength]
    by_cases hd : z∈completes e
    · have hn := hd.1
      have na : z.2∉Ioc ((c:ℝ)-a) c := fun h => disjoint_left.mp dis h hd
      rw [if_neg na,if_pos hd]; exact iff_of_true (by omega) hd
    · simp only [if_neg hd]; split <;> simp_all
  rw [up,dn] at he
  have slab : proposalMeasure π c = (π.prod volume).restrict (univ ×ˢ Ioc (0:ℝ) c) := by
    rw [←Measure.prod_restrict,Measure.restrict_univ]
    rfl
  have subset : completes e ⊆ univ ×ˢ Ioc (0:ℝ) c := fun z hz =>
    ⟨mem_univ _,hz.2.1,hz.2.2.trans (by linarith [bounds z.1.2,a.coe_nonneg])⟩
  rw [slab,Measure.restrict_apply md,inter_eq_left.mpr subset] at he
  rw [←he]
  have ae : arrival=univ ×ˢ Ioc ((c:ℝ)-a) c := by ext; simp [arrival]
  rw [ae,Measure.restrict_apply (MeasurableSet.univ.prod measurableSet_Ioc),
    inter_eq_left.mpr (Set.prod_mono Subset.rfl (Ioc_subset_Ioc_left (sub_nonneg.mpr (show (a:ℝ)≤c from ca)))),
    Measure.prod_prod,measure_univ,one_mul,Real.volume_Ioc]
  simp

section PhaseService
open Matrix MPH1
variable [DecidableEq I] (S : Representation I)
noncomputable def exitNN (j : I) : ℝ≥0 := ⟨S.exitRate j,S.exitRate_nonneg j⟩

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem traffic_load : load S a = (a:ℝ)*∫ t : ℝ, t ∂S.lifetime := by
  have h := S.lifetime_moment 1
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_mul] at h
  rw [h]; rfl

/-- Both factors come from the same stationary marked queue. The total
completion intensity equals the arrival intensity by skip-free flux, and
the stable PH resolvent evaluates to that same number. -/
theorem textbook_normalizer (ha : 0<a) (stable : load S a<1) (bounds : ∀ i, (a:ℝ)+S.exitRate i ≤ c)
    (ca : a≤c) (stationary : (proposalMeasure π c).map (fun z => z.1.1) =
      (proposalMeasure π c).map (nextLength (exitNN S) a c)) :
    ((π.prod volume) (completes (exitNN S)))⁻¹ = ENNReal.ofReal
      (((1-load S a)*(beta S ⬝ᵥ ((rate S a*(1-rate S a)⁻¹) *ᵥ S.exitRate)))⁻¹) := by
  rw [completion_intensity π (exitNN S) a c bounds ca stationary,departure_intensity S a stable,
    ENNReal.ofReal_inv_of_pos (show 0<(a:ℝ) from ha),ENNReal.ofReal_coe_nnreal]

end PhaseService
end LeanQueueingTheory.Queue.PhaseDepartures

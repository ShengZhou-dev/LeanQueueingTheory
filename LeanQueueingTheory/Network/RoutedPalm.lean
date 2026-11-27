import LeanQueueingTheory.Network.RoutedHistories

/-! # The state seen by a customer on an internal link

The marked transition has a source, a state after removal and a state after
admission. Its endpoint marginal is exactly the transition in the network;
its middle marginal is the time-stationary product distribution.
-/
namespace LeanQueueingTheory.Network.RoutedNodes
open MeasureTheory ProbabilityTheory NodeTransfer Markov.MarkedRows
open scoped ENNReal NNReal
variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] {E : I → Type*}
  [∀ i,MeasurableSpace (E i)] [∀ i,Countable (E i)] [∀ i,MeasurableSingletonClass (E i)]
  (S : Nodes I C E) (π : (i : I) → Measure (E i)) [∀ i,IsProbabilityMeasure (π i)]
  (traffic : I × C → ℝ≥0)
noncomputable abbrev productAtom := product (fun i z => π i {z})
local notation "W" => productAtom π
abbrev Configuration (F : I → Type*) := (i : I) → F i
local notation "V" => Configuration E
variable {S traffic} (b : LocalBalance S traffic (fun i z => π i {z}))
  (k l : I × C) (hk : 0<traffic k)

noncomputable def palmMass (s : V × V × V) := (traffic k:ℝ≥0∞)⁻¹*
    (W s.1 * removal S k s.1 s.2.1 * admission S l s.2.1 s.2.2)

include b hk
omit [∀ i,Countable (E i)] [∀ i,MeasurableSingletonClass (E i)] [∀ i,IsProbabilityMeasure (π i)] in
theorem middle_mass (z : V) : (∑' x,∑' y,palmMass (S := S) π (traffic := traffic) k l (x,z,y))=W z := by
  have sum (x : V) : (∑' y,palmMass (S := S) π (traffic := traffic) k l (x,z,y))=
      (traffic k:ℝ≥0∞)⁻¹*(W x*removal S k x z) := by
    simp only [palmMass,← mul_assoc,ENNReal.tsum_mul_left,
      show ∑' y,admission S l z y=1 from (total_lift ..).trans (b.arrival_total l _),mul_one]
  simp only [sum,ENNReal.tsum_mul_left]
  change (traffic k:ℝ≥0∞)⁻¹*push W (removal S k) z=_
  rw [removed b,← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hk.ne') ENNReal.coe_ne_top,one_mul]

theorem palm_normalized : ∑' s,palmMass (S := S) π (traffic := traffic) k l s=1 := by
  rw [ENNReal.tsum_prod']; simp_rw [ENNReal.tsum_prod']; rw [ENNReal.tsum_comm]
  simp_rw [middle_mass π b k l hk]
  exact (tsum_congr (fun z => (product_mass π z).symm)).trans (Measure.pi π).toPMF.tsum_coe

noncomputable def transferPalm : PMF (V × V × V) :=
  ⟨palmMass (S := S) π (traffic := traffic) k l,ENNReal.summable.hasSum_iff.mpr (palm_normalized π b k l hk)⟩

theorem internal_arrival : HasLaw (fun s : V × V × V => s.2.1) (Measure.pi π) (transferPalm π b k l hk).toMeasure := by
  classical
  refine ⟨(measurable_fst.comp measurable_snd).aemeasurable,Measure.ext_of_singleton (fun z => ?_)⟩
  rw [PMF.toMeasure_map _ _ (show Measurable (fun s : V × V × V => s.2.1) from measurable_fst.comp measurable_snd),PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.map_apply,ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod']
  refine Eq.trans ?_ ((middle_mass π b k l hk z).trans (product_mass π z).symm)
  apply tsum_congr; intro x; rw [ENNReal.tsum_comm]; apply tsum_congr; intro y
  rw [tsum_eq_single z]
  · rw [if_pos rfl]; rfl
  · intro a ha; simp [Ne.symm ha]

/-- Projection back to the physical before/after labeled edge, multiplied by its
stationary intensity. The intermediate customer is removed even for self-routing. -/
theorem edge_intensity (R : Routing (I × C)) (x y : V) :
    ((traffic k*R.route k l:ℝ≥0):ℝ≥0∞)*(∑' z,(transferPalm π b k l hk) (x,z,y))=
    W x*((R.route k l:ℝ≥0∞)*thenRate (removal S k) (admission S l) x y) := by
  change _*(∑' z,palmMass (S := S) π (traffic := traffic) k l (x,z,y))=_
  simp only [palmMass,mul_assoc,ENNReal.tsum_mul_left,ENNReal.coe_mul,thenRate]
  have cancel := ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hk.ne') (ENNReal.coe_ne_top (r := traffic k))
  calc
    _ = ((traffic k:ℝ≥0∞)*(traffic k:ℝ≥0∞)⁻¹)*
      (W x*((R.route k l:ℝ≥0∞)*(∑' z,removal S k x z*admission S l z y))) := by ac_rfl
    _ = _ := by rw [cancel,one_mul]

end LeanQueueingTheory.Network.RoutedNodes

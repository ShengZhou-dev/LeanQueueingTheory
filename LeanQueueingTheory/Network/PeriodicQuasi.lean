import LeanQueueingTheory.Network.Observations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.Floor

/-! # A stationary D/D/1 counterexample to the unrestricted Poisson implication

A uniform phase shifts the entire integer lattice. Customer k receives exactly one
unit of service and leaves when customer k+1 arrives. Right-continuous population is one.
-/
namespace LeanQueueingTheory.Network.PeriodicQuasi
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable def phase (w : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 w).val
noncomputable def arrival (w : UnitAddCircle) (k : ℤ) := (k:ℝ)-phase w
noncomputable def departure (w : UnitAddCircle) (k : ℤ) := arrival w k+1
noncomputable def count (a b : ℝ) (w : UnitAddCircle) := (⌊b+phase w⌋-⌊a+phase w⌋).toNat

/-- Counting integers in the service interval identifies the unique customer in service. -/
theorem one_customer (w : UnitAddCircle) (t : ℝ) : ∃! k : ℤ,arrival w k≤t ∧ t<departure w k := by
  refine ⟨⌊t+phase w⌋,⟨?_,?_⟩,?_⟩
  · dsimp [arrival]; linarith only [Int.floor_le (t+phase w)]
  · dsimp [departure,arrival]; linarith only [Int.lt_floor_add_one (t+phase w)]
  · intro k hk; apply (Int.floor_eq_iff.mpr ?_).symm
    dsimp [arrival,departure] at hk; constructor <;> linarith only [hk.1,hk.2]

theorem intensity_window (t : ℝ) (w : UnitAddCircle) : count t (t+1) w=1 := by
  rw [count,add_right_comm,Int.floor_add_one]; simp

private theorem phase_coe (x : ℝ) : phase (x:UnitAddCircle)=Int.fract x := by
  change ((AddCircle.equivIco 1 0 (QuotientAddGroup.mk x)).val:ℝ)=_
  simp

private theorem translated (a b r : ℝ) (w : UnitAddCircle) :
    count (a+r) (b+r) w=count a b (w+(r:UnitAddCircle)) := by
  have rep : ((phase w:ℝ):UnitAddCircle)=w := AddCircle.coe_equivIco
  have eq : phase (w+(r:UnitAddCircle))=Int.fract (phase w+r) := by
    conv_lhs => arg 1; lhs; rw [←rep]
    rw [←AddCircle.coe_add,phase_coe]
  simp only [count,eq,Int.fract,←add_sub_assoc,Int.floor_sub_intCast]
  congr 1; ring_nf

@[fun_prop] theorem measurable_count (a b : ℝ) : Measurable (count a b) := by
  have hp : Measurable phase := measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  exact (Measurable.of_discrete (f := Int.toNat)).comp (((measurable_const.add hp).floor).sub (measurable_const.add hp).floor)

/-- Stationarity of all interval counts simultaneously, under every real shift. -/
theorem stationary {I : Type*} (a b : I → ℝ) (r : ℝ) :
    volume.map (fun w i => count (a i+r) (b i+r) w)=volume.map (fun w i => count (a i) (b i) w) := by
  let f := fun w : UnitAddCircle => fun i => count (a i) (b i) w
  have hf : Measurable f := measurable_pi_iff.mpr (fun i => measurable_count _ _)
  have rot := measurePreserving_add_right (volume : Measure UnitAddCircle) (r:UnitAddCircle)
  simp_rw [translated]; exact (rot.map_eq ▸ (Measure.map_map hf rot.measurable)).symm

/-- Histories consist of all arrival counts after t and all departure counts before t. -/
theorem quasi : QuasiReversible (fun _ _ => (1:ℕ))
    (fun t w (h : ℝ≥0) => count t (t+h) w) (fun t w (h : ℝ≥0) => count (t-h) t w)
    (volume : Measure UnitAddCircle) := by
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  intro t; exact indepFun_const_left _ _

theorem not_poisson (r : ℝ≥0) : ¬ContinuousTime.IsPoissonProcess (fun (t : ℝ≥0) w => count 0 t w) r volume := by
  intro h
  have law := h.count_law 1
  have atone (w : UnitAddCircle) : count 0 1 w=1 := by simpa using intensity_window 0 w
  have zero := law.measure_eq (p := fun n : ℕ => n=0) (measurableSet_singleton 0)
  have null : Probability.Poisson.countLaw r 1 {0}=0 := by simpa [atone] using zero.symm
  have nz := Probability.Poisson.no_arrivals r 1
  rw [measureReal_def,null,ENNReal.toReal_zero] at nz
  exact (Real.exp_pos _).ne' nz.symm

end LeanQueueingTheory.Network.PeriodicQuasi

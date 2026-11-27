import LeanQueueingTheory.Markov.ReturnOccupation
import LeanQueueingTheory.Markov.StationarySubharmonic

/-! # Stationary probabilities and per-arrival rewards from one return cycle -/
namespace LeanQueueingTheory.Markov.BoundedEvents
open MeasureTheory ProbabilityTheory Set RandomMapChain
open scoped ENNReal NNReal
variable {E L : Type*} [Fintype L] [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  (J : BoundedEvents E L)

theorem clock_path {o j : E} (p : J.Reaches o j) :
    Relation.ReflTransGen (fun x y => 0<J.kernel x {y}) o j := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => obtain ⟨l,h,rfl⟩:=e; exact ih.tail (J.positive_step _ l h)

theorem cycle_law (π : Measure E) [IsProbabilityMeasure π]
    (inv : J.kernel.Invariant π) (o : E) (drain : ∀ x,J.Reaches x o) :
    let η:=occupation J.kernel o
    0<η univ ∧ η univ<⊤ ∧ (η univ)⁻¹ • η=π := by
  let η:=occupation J.kernel o
  have finite:=finite_mean_return J.kernel π inv o (J.positive_atom_of_reach π inv o drain)
  obtain ⟨prob,stat⟩:=normalized_occupation J.kernel o finite
  let :=prob
  have eq:=invariant_unique_of_meet J.kernel _ π stat inv (fun x y => ⟨o,J.clock_path (drain x),J.clock_path (drain y)⟩)
  refine ⟨?_,(occupation_total J.kernel o).symm ▸ finite,eq⟩
  by_contra! z
  have norm:=congrArg (fun ν : Measure E => ν univ) eq
  simp [nonpos_iff_eq_zero.mp z] at norm

noncomputable def cycleReward (o : E) (f : E → ℝ≥0∞) :=
  ∫⁻ w,∑' n : ℕ,(avoid o n).indicator (fun w => f (state n o w)) w ∂law J.kernel

/-- f is a count or work rate during a holding interval, r a constant
offered intensity. The clock holding time has mean 1/v and the offered
mark probability per tick is r/v. They cancel in the ratio. -/
theorem per_arrival_reward (π : Measure E) [IsProbabilityMeasure π]
    (inv : J.kernel.Invariant π) (o : E) (drain : ∀ x,J.Reaches x o) (r : ℝ≥0) (hr : 0<r) (f : E → ℝ≥0∞) :
    J.cycleReward o (fun i => f i/(J.speed:ℝ≥0∞))/
      J.cycleReward o (fun _ => (r:ℝ≥0∞)/J.speed)=(∫⁻ i,f i ∂π)/(r:ℝ≥0∞) := by
  obtain ⟨pos,fin,eq⟩:=J.cycle_law π inv o drain
  let η:=occupation J.kernel o
  let v : ℝ≥0∞:=J.speed
  have v0 : v≠0:=ENNReal.coe_ne_zero.mpr J.positive.ne'
  have vf : v≠⊤:=ENNReal.coe_ne_top
  have r0 : (r:ℝ≥0∞)≠0:=ENNReal.coe_ne_zero.mpr hr.ne'
  rw [←eq,lintegral_smul_measure]
  unfold cycleReward
  rw [excursion_reward J.kernel o (fun i => f i/(J.speed:ℝ≥0∞)),excursion_reward J.kernel o (fun _ => (r:ℝ≥0∞)/J.speed)]
  simp only [div_eq_mul_inv,lintegral_mul_const'' _ Measurable.of_discrete.aemeasurable,lintegral_const,smul_eq_mul]
  change ((∫⁻ x,f x ∂η)*v⁻¹)*((↑r*η univ)*v⁻¹)⁻¹=(η univ)⁻¹*(∫⁻ x,f x ∂η)*(↑r:ℝ≥0∞)⁻¹
  rw [ENNReal.mul_inv (Or.inl (mul_ne_zero r0 pos.ne')) (Or.inr (ENNReal.inv_ne_zero.mpr vf)),
    ENNReal.mul_inv (Or.inl r0) (Or.inr pos.ne'),inv_inv]
  calc
    _=(v⁻¹*v)*((η univ)⁻¹*(∫⁻ x,f x ∂η)*(↑r:ℝ≥0∞)⁻¹) := by ac_rfl
    _=_ := by rw [ENNReal.inv_mul_cancel v0 vf,one_mul]

end LeanQueueingTheory.Markov.BoundedEvents

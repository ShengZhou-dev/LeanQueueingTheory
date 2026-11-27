import LeanQueueingTheory.Network.RoutedNodes
import LeanQueueingTheory.Markov.UniformizedGenerator
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # The population factor for networks with state-dependent external arrivals

The arrival multiplier between adjacent population vectors is the ratio of
their weights. Fixed populations on closed chains enter through the same
identity, without requiring a positive probability under a separate open law.
-/
namespace LeanQueueingTheory.Network.PopulationGate
open MeasureTheory ProbabilityTheory NodeTransfer Markov
open scoped ENNReal NNReal
variable {E G : Type*} [Fintype G]

structure Mechanisms (E G : Type*) where
  input : G → Rates E
  exit : G → Rates E
  within : Rates E
  source : G → ℝ≥0

variable (J : Mechanisms E G) (w h : E → ℝ≥0∞) (g : G → E → ℝ≥0∞)

structure Flows : Prop where
  external : ∀ c x,total (J.input c) x=J.source c
  exit_flux : ∀ c y,push w (J.exit c) y=(J.source c:ℝ≥0∞)*w y
  internal_balance : ∀ y,push w J.within y + ∑ c,push w (J.input c) y=
    w y*(total J.within y + ∑ c,total (J.exit c) y)

/-- The potential may vanish outside the feasible population class. -/
structure Compatible : Prop where
  arrival : ∀ c x y,J.input c x y ≠ 0 → h x*g c x=h y
  exit : ∀ c x y,J.exit c x y ≠ 0 → h x=h y*g c y
  same : ∀ x y,J.within x y ≠ 0 → h x=h y

noncomputable def rates (x y : E) := J.within x y + ∑ c,(J.exit c x y+g c x*J.input c x y)

private theorem transfer (K : Rates E) (a b : E → ℝ≥0∞) (y : E) (rel : ∀ x,K x y≠0 → a x=b y) :
    push (fun x => a x*w x) K y=b y*push w K y := by
  unfold push; rw [← ENNReal.tsum_mul_left]; apply tsum_congr; intro x
  dsimp only
  by_cases k : K x y=0
  · simp [k]
  · rw [rel x k,mul_assoc]

theorem balance (F : Flows J w) (H : Compatible J h g) (y : E) :
    push (fun x => h x*w x) (rates J g) y=(h y*w y)*total (rates J g) y := by
  have ins (c : G) : push (fun x => h x*w x) (fun x z => g c x*J.input c x z) y=h y*push w (J.input c) y := by
    rw [← transfer w (J.input c) (fun x => h x*g c x) h y (fun x => H.arrival c x y)]
    apply tsum_congr; intro x; dsimp only; ac_rfl
  have out (c : G) : push (fun x => h x*w x) (J.exit c) y=(h y*g c y)*((J.source c:ℝ≥0∞)*w y) := by
    rw [transfer w _ h (fun z => h z*g c z) y (fun x => H.exit c x y),F.exit_flux]
  have inside := transfer w J.within h h y (fun x => H.same x y)
  have row : total (rates J g) y=total J.within y+((∑ c,total (J.exit c) y)+∑ c,g c y*(J.source c:ℝ≥0∞)) := by
    simp only [total,rates,ENNReal.tsum_add,Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),Finset.sum_add_distrib,
      ENNReal.tsum_mul_left,show ∀ c,∑' z,J.input c y z=J.source c from fun c => F.external c y]
  have col : push (fun x => h x*w x) (rates J g) y=
      h y*push w J.within y+((∑ c,(h y*g c y)*((J.source c:ℝ≥0∞)*w y))+∑ c,h y*push w (J.input c) y) := by
    simp only [push,rates,mul_add,Finset.mul_sum,ENNReal.tsum_add,Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),Finset.sum_add_distrib]
    exact congrArg₂ (·+·) inside (congrArg₂ (·+·) (Finset.sum_congr rfl (fun c _ => out c)) (Finset.sum_congr rfl (fun c _ => ins c)))
  have scalar (c : G) : h y*g c y*((J.source c:ℝ≥0∞)*w y)=(h y*w y)*(g c y*(J.source c:ℝ≥0∞)) := by ac_rfl
  rw [row,col,add_comm (∑ c,_*(_*w y)),← add_assoc,← Finset.mul_sum,← mul_add,F.internal_balance]
  simp only [scalar,← Finset.mul_sum]; ring

/-- A finite positive normalizer turns the weighted counting measure into a probability. -/
noncomputable def law (v : E → ℝ≥0∞) (pos : (∑' x,v x)≠0) (finite : (∑' x,v x)≠∞) : PMF E :=
  PMF.normalize v pos finite

section Kernel
variable [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] (K : Rates E)
  (c : ℝ≥0) (hc : c≠0) (bound : ∀ x,total K x≤c)

open Classical in
noncomputable def padded (x y : E) := K x y + if x=y then (c:ℝ≥0∞)-total K x else 0

omit [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] in
include bound in
private theorem sum_padded (x : E) : ∑' y,padded K c x y=c := by
  classical
  simp only [padded,ENNReal.tsum_add,tsum_ite_eq']; exact add_tsub_cancel_of_le (bound x)

noncomputable def proposal (hc : c≠0) (bound : ∀ x,total K x≤c) (x : E) : PMF E := ⟨fun y => padded K c x y*(c:ℝ≥0∞)⁻¹,by
  apply ENNReal.summable.hasSum_iff.mpr; rw [ENNReal.tsum_mul_right,sum_padded K c bound,
    ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top]⟩

noncomputable def kernel : Kernel E E := ⟨fun x => (proposal K c hc bound x).toMeasure,Measurable.of_discrete⟩
instance : IsMarkovKernel (kernel K c hc bound) := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (proposal K c hc bound x).toMeasure)⟩

theorem stationary (v : E → ℝ≥0∞) (pos : (∑' x,v x)≠0) (finite : (∑' x,v x)≠∞)
    (flux : ∀ y,push v K y=v y*total K y) (t : ℝ≥0) :
    (Uniformization.transition (kernel K c hc bound) c t).Invariant (law v pos finite).toMeasure := by
  classical
  apply Uniformization.invariant _ _ _
  apply Measure.ext_of_singleton; intro y
  rw [Measure.bind_apply (measurableSet_singleton _) (kernel K c hc bound).aemeasurable,lintegral_countable']
  have eq (x) : kernel K c hc bound x {y}=padded K c x y*(c:ℝ≥0∞)⁻¹ := PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
  simp only [eq,law,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.normalize_apply]
  have each (x) : padded K c x y*(c:ℝ≥0∞)⁻¹*(v x*(∑' z,v z)⁻¹)=
      (v x*padded K c x y)*((c:ℝ≥0∞)⁻¹*(∑' z,v z)⁻¹) := by ac_rfl
  simp_rw [each]; rw [ENNReal.tsum_mul_right]
  have weight : ∑' x,v x*padded K c x y=v y*c := by
    simp only [padded,mul_add,mul_ite,mul_zero,ENNReal.tsum_add,tsum_ite_eq]
    change push v K y+_=_
    rw [flux,← mul_add,add_tsub_cancel_of_le (bound y)]
  rw [weight,← mul_assoc, mul_assoc (v y),ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top,mul_one]
end Kernel

end LeanQueueingTheory.Network.PopulationGate

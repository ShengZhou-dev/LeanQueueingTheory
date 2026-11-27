import LeanQueueingTheory.Network.PopulationGate
import LeanQueueingTheory.Markov.InvariantUniqueness

/-! # Two exponential FCFS nodes with a common state-dependent external arrival rate

The six reachable states are (0,0), (1,0), (0,1), (2,0), (1,1), (0,2).
Each station admits external arrivals at rate one when the network is empty,
two when it contains one customer and zero at two. Each busy server has rate one.
-/
namespace LeanQueueingTheory.Network.BCMP.GateExample
open MeasureTheory ProbabilityTheory Markov NodeTransfer PopulationGate
open scoped ENNReal NNReal

def pop : Fin 6 → ℕ × ℕ := ![(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
def input (k : ℕ) : ℕ := if k=0 then 1 else if k=1 then 2 else 0

def rateNat (i j : Fin 6) : ℕ :=
  let (a,b) := pop i
  let y := pop j
  (if y=(a+1,b) then input (a+b) else 0)+(if y=(a,b+1) then input (a+b) else 0)+
  (if 0<a ∧ y=(a-1,b) then 1 else 0)+(if 0<b ∧ y=(a,b-1) then 1 else 0)

def weightNat (i : Fin 6) := if (pop i).1+(pop i).2=2 then (2:ℕ) else 1
def rate (i j : Fin 6) : ℝ≥0∞ := rateNat i j
def weight (i : Fin 6) : ℝ≥0∞ := weightNat i

theorem rows : ∀ i,total rate i≤(5:ℝ≥0) := by
  have comp : ∀ i : Fin 6,(∑ j,rateNat i j)≤5 := by decide +kernel
  intro i; rw [total,tsum_fintype]; change (∑ j,(rateNat i j:ℝ≥0∞))≤5
  exact_mod_cast comp i

theorem detailed (i j : Fin 6) : weight i*rate i j=weight j*rate j i := by
  have comp : ∀ i j : Fin 6,weightNat i*rateNat i j=weightNat j*rateNat j i := by decide +kernel
  unfold weight rate; exact_mod_cast comp i j

theorem mass_total : ∑' i,weight i=9 := by
  have comp : ∑ i,weightNat i=9 := by decide +kernel
  rw [tsum_fintype]; unfold weight; exact_mod_cast comp

noncomputable abbrev dist := law weight (by rw [mass_total]; norm_num) (by rw [mass_total]; norm_num)
noncomputable abbrev dynamics := kernel rate 5 (by norm_num) rows

theorem stationary (t : ℝ≥0) : (Uniformization.transition dynamics 5 t).Invariant dist.toMeasure := by
  apply PopulationGate.stationary
  intro y; unfold push; simp_rw [detailed _ y]; rw [ENNReal.tsum_mul_left]; rfl

private theorem possible (i j : Fin 6) (h : 0<rateNat i j) : 0<dynamics i {j} := by
  have atom : dynamics i {j}=padded rate 5 i j*(5:ℝ≥0∞)⁻¹ := PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
  have hr : 0<rate i j := Nat.cast_pos.mpr h
  rw [atom]; exact ENNReal.mul_pos ((hr.trans_le (le_add_right le_rfl)).ne') (by norm_num)

theorem unique (ν : Measure (Fin 6)) [IsProbabilityMeasure ν] (inv : ∀ t,(Uniformization.transition dynamics 5 t).Invariant ν) : ν=dist.toMeasure := by
  let R := fun i j : Fin 6 => 0<dynamics i {j}
  have toEmpty (i : Fin 6) : Relation.ReflTransGen R i 0 := by
    have a : R 1 0 := possible 1 0 (by decide)
    have d : R 2 0 := possible 2 0 (by decide)
    fin_cases i
    · exact .refl
    · exact .single a
    · exact .single d
    · exact (.single (possible 3 1 (by decide)) : Relation.ReflTransGen R 3 1).tail a
    · exact (.single (possible 4 1 (by decide)) : Relation.ReflTransGen R 4 1).tail a
    · exact (.single (possible 5 2 (by decide)) : Relation.ReflTransGen R 5 2).tail d
  exact invariant_unique_of_meet dynamics _ _ ((Uniformization.invariant_iff _ (by norm_num : (0:ℝ≥0)<5) _).mp inv)
    ((Uniformization.invariant_iff _ (by norm_num : (0:ℝ≥0)<5) _).mp stationary) (fun i j => ⟨0,toEmpty i,toEmpty j⟩)

theorem atom (i : Fin 6) : dist.toMeasure.real {i}=(weightNat i:ℝ)/9 := by
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),dist,law,PMF.normalize_apply,mass_total,ENNReal.toReal_mul]
  norm_num [weight,div_eq_mul_inv]

/-- All four points of the unit square are feasible and have positive mass.
Their cross-products differ, even allowing arbitrary unnormalized node factors. -/
theorem no_product : ¬∃ (u v : ℕ → ℝ) (z : ℝ),∀ i : Fin 6,dist.toMeasure.real {i}=z*u (pop i).1*v (pop i).2 := by
  rintro ⟨u,v,z,h⟩
  have determinant : dist.toMeasure.real {(0:Fin 6)}*dist.toMeasure.real {(4:Fin 6)}=
      dist.toMeasure.real {(1:Fin 6)}*dist.toMeasure.real {(2:Fin 6)} := by
    simp only [h]; change z*u 0*v 0*(z*u 1*v 1)=z*u 1*v 0*(z*u 0*v 1); ring
  simp only [atom] at determinant
  norm_num [show weightNat 0=1 by decide,show weightNat 4=2 by decide,show weightNat 1=1 by decide,
    show weightNat 2=1 by decide] at determinant

end LeanQueueingTheory.Network.BCMP.GateExample

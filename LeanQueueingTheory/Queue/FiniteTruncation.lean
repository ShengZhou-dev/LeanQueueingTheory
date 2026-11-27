import LeanQueueingTheory.Queue.FiniteBlocking
import LeanQueueingTheory.Markov.InvariantUniqueness

/-! # Finite-buffer blocking in terms of the infinite-buffer tail

A downward step of the postdeparture population is at most one. The
interior balance equations thus survive truncation at k without a term
from the omitted states. Normalization fixes the boundary equation.
-/
namespace LeanQueueingTheory.Queue.FiniteMG1
open MeasureTheory ProbabilityTheory Matrix Markov Probability.Randomization Set
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false
variable (r : ℝ≥0) (B : Measure ℝ≥0) [IsProbabilityMeasure B]

noncomputable def unlimited : Kernel ℕ ℕ where
  toFun n := (arrivals r ∘ₘ B).map (fun a => n-1+a)
  measurable' := Measurable.of_discrete

instance : IsMarkovKernel (unlimited r B) := ⟨fun _ => Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable⟩

omit [IsProbabilityMeasure B] in
private theorem below (k : ℕ) (j : Fin k) (i : Level k) :
    transition k B r i {j.castSucc} = unlimited r B i {j.val} := by
  change (Measure.map _ _) _=(Measure.map _ _) _
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  congr 1; ext a; change next k i a=j.castSucc ↔ i.val-1+a=j.val
  rw [Fin.ext_iff]; change min k (i.val-1+a)=j.val ↔ _
  have hj:=j.isLt; omega

omit [IsProbabilityMeasure B] in
private theorem unreachable (k : ℕ) (j : Fin k) (i : ℕ) (hi : k < i) :
    unlimited r B i {j.val}=0 := by
  change (Measure.map _ _) _=0
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  apply measure_mono_null (t := ∅) _ measure_empty
  intro a ha; change i-1+a=j.val at ha; have hj:=j.isLt; omega

variable (hm : Integrable (fun s : ℝ≥0 => (s:ℝ)) B) {k : ℕ}
  (q : Measure ℕ) [IsProbabilityMeasure q] (inv : (unlimited r B).Invariant q)
include inv

private theorem interior_restriction (j : Fin k) :
    ((fun i : Level k => q.real {i.val}) ᵥ* embedded k r (serviceLaw B hm)) j.castSucc =
      q.real {j.val} := by
  have eq : q {j.val} = ∑ i : Level k, (transition k B r i {j.castSucc})*q {i.val} := by
    calc
      _ = (unlimited r B ∘ₘ q) {j.val} := congrArg (fun m : Measure ℕ => m {j.val}) inv.symm
      _ = ∑' i : ℕ,unlimited r B i {j.val}*q {i} := by
        rw [Measure.bind_apply (measurableSet_singleton _) (unlimited r B).aemeasurable,lintegral_countable']
      _ = _ := by
        rw [tsum_eq_sum (s := Finset.range (k+1)) (fun i hi => by
          rw [unreachable r B k j i (by simp only [Finset.mem_range,not_lt] at hi; omega),zero_mul]),←Fin.sum_univ_eq_sum_range]
        simp_rw [below r B k j]
  have real := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at real
  simpa only [vecMul,dotProduct,embedded_eq,measureReal_def,ENNReal.toReal_mul,mul_comm] using real.symm

theorem restricted_row :
    (fun i : Level k => q.real {i.val}) ᵥ* embedded k r (serviceLaw B hm)=fun i => q.real {i.val} := by
  let u := fun i : Level k => q.real {i.val}
  let M := embedded k r (serviceLaw B hm)
  have rows (i : Level k) : ∑ j,M i j=1 := ((birth k r).terminal_stochastic _ (start i)).2
  have all : (∑ j,(u ᵥ* M) j)=∑ j,u j := by
    simp only [vecMul,dotProduct]; rw [Finset.sum_comm]; simp only [←Finset.mul_sum,rows,mul_one]
  have sub (j : Fin k) : (u ᵥ* M) j.castSucc=u j.castSucc := interior_restriction r B hm q inv j
  change u ᵥ* M=u; funext j
  induction j using Fin.lastCases with
  | cast i => exact sub i
  | last =>
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc (f := u)] at all
    simp only [sub] at all; linarith

noncomputable def prefixMass (q : Measure ℕ) (k : ℕ) := ∑ i : Level k,q.real {i.val}

omit inv in
theorem prefix_and_tail : prefixMass q k+q.real (Ici (k+1))=1 := by
  have eq : (Finset.range (k+1):Set ℕ)ᶜ=Ici (k+1) := by ext n; simp
  rw [←eq,measureReal_compl (Finset.measurableSet _),probReal_univ,prefixMass,Fin.sum_univ_eq_sum_range (fun n => q.real {n}) (k+1),sum_measureReal_singleton]; ring

/-- For a stable infinite queue, the tail in (6.3.69) includes k+1.
The same expression gives zero in the degenerate zero-load case. -/
theorem tail_blocking {ρ : ℝ} (load : (r:ℝ)*(∫ s : ℝ≥0,(s:ℝ) ∂B)=ρ) (hr : 0<r) (stable : ρ<1)
    (idle : q.real {0}=1-ρ) :
    let d := prefixMass q k
    let p := fun i : Level k => q.real {i.val}/d
    let tail := q.real (Ici (k+1))
    calendar r (serviceLaw B hm) p (Fin.last (k+1))=(1-ρ)*tail/(1-ρ*tail) ∧
      ∀ i : Level k,calendar r (serviceLaw B hm) p i.castSucc=q.real {i.val}/(1-ρ*tail) := by
  intro d p tail
  have dpos : 0<d := lt_of_lt_of_le (by change 0<q.real {0}; rw [idle]; linarith)
    (Finset.single_le_sum (f := fun i : Level k => q.real {i.val}) (fun _ _ => measureReal_nonneg) (Finset.mem_univ 0))
  have nn (i) : 0≤p i := div_nonneg measureReal_nonneg dpos.le
  have mass : ∑ i,p i=1 := by simp only [p,←Finset.sum_div]; exact div_self dpos.ne'
  have st : p ᵥ* embedded k r (serviceLaw B hm)=p := by
    have eq : p=d⁻¹ • (fun i : Level k => q.real {i.val}) := by ext; simp [p,div_eq_mul_inv,mul_comm]
    rw [eq,smul_vecMul,restricted_row r B hm q inv]
  have hit := blocking_calendar r _ p mass st hr (positive_cycle r B hm p nn mass st hr)
  have mean : (∫ t,t ∂(serviceLaw B hm).law)=∫ t : ℝ≥0,(t:ℝ) ∂B :=
    integral_map NNReal.continuous_coe.measurable.aemeasurable (by fun_prop)
  dsimp only at hit; rw [mean,load] at hit
  have dt : d+tail=1 := prefix_and_tail q
  have rhoNonneg : 0≤ρ := load ▸ mul_nonneg r.coe_nonneg (integral_nonneg fun s => s.coe_nonneg)
  have point : p 0=(1-ρ)/d := by change q.real {0}/d=_; rw [idle]
  have norm : ρ+p 0=(1-ρ*tail)/d := by rw [point]; field_simp [dpos.ne']; nlinarith [congrArg (ρ*·) dt]
  have denom : 0<1-ρ*tail := by
    have le : tail≤1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left le rhoNonneg]
  constructor
  · rw [hit.1,norm]; field_simp [dpos.ne',denom.ne']; nlinarith [congrArg (ρ*·) dt]
  · intro i; rw [hit.2,norm]; dsimp only [p]; field_simp

end LeanQueueingTheory.Queue.FiniteMG1

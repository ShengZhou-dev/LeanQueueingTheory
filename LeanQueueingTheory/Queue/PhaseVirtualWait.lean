import Mathlib.LinearAlgebra.Matrix.Bilinear
import LeanQueueingTheory.Queue.PhaseMultiStability
import LeanQueueingTheory.Markov.BlockClockSeries

/-! # Virtual waiting at an arbitrary calendar epoch, equation (7.5.40)

At tail level n all servers are busy and n customers wait. A tagged FCFS
customer still waits at time t exactly when at most n of the potential
full-rate completions have occurred. -/
namespace LeanQueueingTheory.Queue.PhaseMulti
open Markov Markov.QuasiBirthDeath Markov.PhaseType Matrix MeasureTheory ProbabilityTheory Set NormedSpace
open scoped NNReal ENNReal Matrix.Norms.Operator
variable {J I : Type*}

def above (k : ℕ) : Set (StripState J I) := ⋃ u : ℕ×I,{Sum.inr (u.1+k,u.2)}

theorem above_iff (k n : ℕ) (i : I) : Sum.inr (n,i)∈above (J:=J) k ↔ k≤n := by
  simp only [above,mem_iUnion,mem_singleton_iff,Sum.inr.injEq,Prod.mk.injEq,Prod.exists]
  constructor
  · rintro ⟨m,j,h,_⟩; omega
  · intro h; exact ⟨n-k,i,by omega,rfl⟩

variable [Fintype J] [Fintype I] [DecidableEq I]
  [MeasurableSpace (StripState J I)] [MeasurableSingletonClass (StripState J I)]

variable (π : Measure (StripState J I)) [IsProbabilityMeasure π]
  (p : Matrix Unit I ℝ) (R : Matrix I I ℝ)
  (geo : ∀ n j,π.real {.inr (n,j)}=(p*R^n) () j)
  (series : HasSum (fun n : ℕ => R^n) (1-R)⁻¹)
include geo series

omit [Fintype J] in
theorem above_mass (k : ℕ) : π.real (above k)=∑ j,(p*(1-R)⁻¹*R^k) () j := by
  classical
  have inj : Function.Injective (fun u : ℕ×I => (Sum.inr (u.1+k,u.2):StripState J I)) := by
    rintro ⟨n,i⟩ ⟨m,j⟩ h
    obtain ⟨e,rfl⟩:=Prod.mk.inj (Sum.inr.inj h)
    exact Prod.ext (Nat.add_right_cancel e) rfl
  have dis : Pairwise (fun u v : ℕ×I => Disjoint ({Sum.inr (u.1+k,u.2)}:Set (StripState J I)) {Sum.inr (v.1+k,v.2)}) :=
    fun _ _ ne => Set.disjoint_singleton.mpr (inj.ne ne)
  rw [measureReal_def,above,measure_iUnion dis (fun _ => measurableSet_singleton _),ENNReal.tsum_prod',ENNReal.tsum_comm,tsum_fintype]
  have fin (j : I) : (∑' n : ℕ,π {Sum.inr (n+k,j)})≠⊤ := by
    apply ne_top_of_le_ne_top (measure_ne_top π Set.univ)
    rw [←measure_iUnion]
    · exact measure_mono (subset_univ _)
    · intro n m ne; apply Set.disjoint_singleton.mpr; intro eq
      exact ne (Nat.add_right_cancel (congrArg Prod.fst (Sum.inr.inj eq)))
    · exact fun _ => measurableSet_singleton _
  rw [ENNReal.toReal_sum (fun j _ => fin j)]
  let L:=((mulLeftLinearMap I ℝ p).toContinuousLinearMap)
  let D:=((mulRightLinearMap Unit ℝ (R^k)).toContinuousLinearMap)
  have h : HasSum (fun n : ℕ => p*R^n*R^k) (p*(1-R)⁻¹*R^k):= D.hasSum (L.hasSum series)
  apply Finset.sum_congr rfl
  intro j _
  rw [ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  apply HasSum.tsum_eq
  apply (Pi.hasSum.mp (Pi.hasSum.mp h ()) j).congr_fun
  intro n
  simpa only [pow_add,Matrix.mul_assoc,measureReal_def] using geo (n+k) j

theorem poisson_virtual (g t : ℝ≥0) :
    ((Probability.Poisson.countLaw g t).prod π).real {z | z.2∈above z.1}=
    ∑ j,(p*(1-R)⁻¹*exp ((t:ℝ) • ((g:ℝ) • (R-1)))) () j := by
  let ν:=Probability.Poisson.countLaw g t
  have val (n : ℕ) := above_mass π p R geo series n
  change (ν.prod π).real _=_
  rw [measureReal_def,Measure.prod_apply (.of_discrete : MeasurableSet {z : ℕ×StripState J I | z.2∈above z.1}),
    lintegral_countable',ENNReal.tsum_toReal_eq (fun n => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  let a:=p*(1-R)⁻¹
  let E:=exp ((t:ℝ) • ((g:ℝ) • (R-1)))
  have h : HasSum (fun n : ℕ => ν.real {n} • R^n) E :=
    Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => BatchMarkov.poisson_series R g t i j
  have h' : HasSum (fun n : ℕ => a*(ν.real {n} • R^n)) (a*E) :=
    (mulLeftLinearMap I ℝ a).toContinuousLinearMap.hasSum h
  apply HasSum.tsum_eq
  apply (hasSum_sum (s:=Finset.univ) fun j _ => Pi.hasSum.mp (Pi.hasSum.mp h' ()) j).congr_fun
  intro n
  change (π (above n)*ν {n}).toReal=_
  simp only [ENNReal.toReal_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum]
  change π.real (above n)*ν.real {n}=_
  rw [val,mul_comm]

section Physical
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H] (A : Representation H)
  (b : ℕ) (r : ℝ≥0) [MeasurableSpace (StripState (Low b H) H)] [MeasurableSingletonClass (StripState (Low b H) H)]

omit geo series in
theorem virtual_wait (load : PhaseClock.frequency A<service b r)
    (conn : (blocks A b r).events.Communicates) :
    let B:=blocks A b r
    ∃ μ : Measure (StripState (Low b H) H), IsProbabilityMeasure μ ∧
      (∀ t,(Uniformization.transition B.events.kernel B.speed t).Invariant μ) ∧
      ∀ t : ℝ≥0, ((Probability.Poisson.countLaw (service b r) t).prod μ).real {z | z.2∈above z.1}=
        ∑ j,((Matrix.of fun (_ : Unit) (i : H) => μ.real {Sum.inr (0,i)})*(1-B.rateMatrix)⁻¹*
          exp ((t:ℝ) • ((service b r:ℝ) • (B.rateMatrix-1)))) () j := by
  let B:=blocks A b r
  obtain ⟨μ,hμ,inv⟩:=stationary A b r load
  let := hμ
  let o : Low b H := (0,Classical.arbitrary H)
  have layers:=(B.calendar μ inv o conn).1
  exact ⟨μ,hμ,inv,fun t => poisson_virtual μ _ _ (fun n j => congrArg (fun M : Matrix Unit H ℝ => M () j) (layers n))
    (B.series μ inv o conn) _ t⟩
end Physical

end LeanQueueingTheory.Queue.PhaseMulti

import LeanQueueingTheory.Queue.PhaseMultiFiniteLaw
import LeanQueueingTheory.Markov.StationaryTests

/-! # The arrival intensity at stationarity, including blocked PH offers -/
namespace LeanQueueingTheory.Queue.PhaseMulti
open Matrix Markov Markov.PhaseType PhaseClock MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (T : Representation I)
  (N : ℕ) (g : ℝ≥0) (d : ℕ → ℝ≥0) (empty : d 0=0) (bound : ∀ n,d n≤g)

private theorem fixed_diff (r : ℝ≥0) (i : I) (f : I → ℝ) :
    (∑ j,(MPH1.fixedRate r i j:ℝ)*(f j-f i))=0 := by
  simp [MPH1.fixedRate,apply_ite ((↑) : ℝ≥0 → ℝ),ite_mul]

theorem phase_generator (f : I → ℝ) (n : ℕ) (i : I) :
    (finitePopulation T N g d empty bound).clock.generator (fun x => f x.2) (n,i)=
      ((BatchMarkov.background T).G *ᵥ f) i := by
  rw [←phase_change,BoundedEvents.generator,Fintype.sum_prod_type,Fin.sum_univ_three]
  change (∑ j,(accepted T N n i j:ℝ)*(f j-f i))+
    (∑ j,((silent T i j+MPH1.fixedRate (g-d n) i j+rejected T N n i j:ℝ≥0):ℝ)*(f j-f i))+
    (∑ j,(MPH1.fixedRate (d n) i j:ℝ)*(f j-f i))=_
  simp only [NNReal.coe_add,add_mul,Finset.sum_add_distrib,fixed_diff,add_zero]
  by_cases h:n<N <;> simp [accepted,rejected,h,add_comm]

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem offered_intensity (π : Measure (ℕ×I)) [IsProbabilityMeasure π]
    (inv : (finitePopulation T N g d empty bound).clock.kernel.Invariant π) :
    (∫ x : ℕ×I,T.exitRate x.2 ∂π)=frequency T := by
  have integ (f : I → ℝ) : Integrable (fun x : ℕ×I => f x.2) π := by
    apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ i,‖f i‖)
    exact ae_of_all _ fun x => Finset.single_le_sum (fun j _ => norm_nonneg (f j)) (Finset.mem_univ x.2)
  have h:=(finitePopulation T N g d empty bound).clock.invariant_test π inv _ (integ (BatchMarkov.potential T))
  have ev (x : ℕ×I) : (finitePopulation T N g d empty bound).clock.generator (fun y => BatchMarkov.potential T y.2) x=
      -1+BatchMarkov.meanGap T*T.exitRate x.2 := (phase_generator T N g d empty bound _ x.1 x.2).trans
        (congrFun (BatchMarkov.potential_drift T) x.2)
  simp only [ev,integral_add (integrable_const _) ((integ T.exitRate).const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul] at h
  apply (mul_eq_one_iff_eq_inv₀ (mean_pos T).ne').mp
  linarith [mul_comm (BatchMarkov.meanGap T) (∫ x : ℕ×I,T.exitRate x.2 ∂π)]

omit [MeasurableSingletonClass I] in
theorem capacity_flux (π : Measure (ℕ×I)) (c : ℝ)
    (atoms : ∀ i,π.real {(N,i)}=c*finiteWeight T N d N i) :
    (∑ i,π.real {(N,i)}*T.exitRate i)=c := by
  simp only [atoms,mul_assoc,←Finset.mul_sum]
  change c*(finiteWeight T N d N ⬝ᵥ T.exitRate)=c
  rw [top_flux,mul_one]

end LeanQueueingTheory.Queue.PhaseMulti

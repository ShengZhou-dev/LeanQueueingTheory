import LeanQueueingTheory.Queue.FiniteMG1
import LeanQueueingTheory.Markov.BatchMarkovTransform
import LeanQueueingTheory.Markov.PeriodOccupation
import LeanQueueingTheory.Markov.FiniteStationaryRow

/-! # A finite-buffer M/G/1 interdeparture cycle driven by a Poisson arrival counter

The busy state counts waiting customers; the customer in service occupies
a separate place. One completion therefore leaves the terminal waiting
population as the next postdeparture queue length.
-/
namespace LeanQueueingTheory.Queue.FiniteMG1
open MeasureTheory ProbabilityTheory Matrix Markov Set NormedSpace
open scoped ENNReal NNReal Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ}
abbrev Level (k : ℕ) := Fin (k+1)

def fill (x : Level k) (a : ℕ) : Level k := ⟨min k (x.val+a),by omega⟩
def start (x : Level k) : Level k := ⟨x.val-1,by have h:=x.isLt; omega⟩

theorem fill_add (x : Level k) (a b : ℕ) : fill (fill x a) b=fill x (a+b) := by
  apply Fin.ext; dsimp [fill]; omega

noncomputable def offer (k : ℕ) : Matrix (Level k) (Level k) ℝ := fun x y => if fill x 1=y then 1 else 0

noncomputable def birth (k : ℕ) (r : ℝ≥0) : ConservativeGenerator (Level k) where
  G := (r:ℝ) • (offer k-1)
  off i j ne := by simp [offer,ne]; split <;> positivity
  balanced i := by simp [offer,Matrix.one_apply,Finset.sum_sub_distrib,← Finset.mul_sum]

theorem offer_pow (a : ℕ) (x y : Level k) : (offer k^a) x y=if fill x a=y then 1 else 0 := by
  induction a generalizing x with
  | zero =>
    have eq : fill x 0=x := Fin.ext (by dsimp [fill]; omega)
    simp [eq,Matrix.one_apply]
  | succ a ih =>
    rw [pow_succ',Matrix.mul_apply]
    simp only [offer,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [ih,fill_add,Nat.add_comm 1]

/-- The matrix exponential at a fixed service age gives the same capped
population as feeding every point of the Poisson input to the buffer. -/
theorem birth_law (r t : ℝ≥0) (x y : Level k) :
    exp ((t:ℝ) • (birth k r).G) x y = ((poissonMeasure (r*t)).map (fill x)).real {y} := by
  change exp ((t:ℝ) • ((r:ℝ) • (offer k-1))) x y=_
  rw [← (BatchMarkov.poisson_series (offer k) r t x y).tsum_eq]
  let μ:= poissonMeasure (r*t)
  have eq : μ.map (fill x) {y}=∑' a,if fill x a=y then μ {a} else 0 := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
      ←lintegral_indicator_one (Measurable.of_discrete (f := fill x) (measurableSet_singleton y)), lintegral_countable']
    simp [Set.indicator,ite_mul]
  change _=(μ.map (fill x) {y}).toReal
  rw [eq,ENNReal.tsum_toReal_eq (fun a => by split <;> simp)]
  apply tsum_congr; intro a
  by_cases h : fill x a=y <;> simp [offer_pow,h,μ,Probability.Poisson.countLaw,measureReal_def]

noncomputable def serviceLaw (B : Measure ℝ≥0) [IsProbabilityMeasure B] (finiteMean : Integrable (fun x : ℝ≥0 => (x:ℝ)) B) : PeriodLaw where
  law := B.map (fun x : ℝ≥0 => (x:ℝ))
  probability := Measure.isProbabilityMeasure_map NNReal.continuous_coe.measurable.aemeasurable
  supported := (ae_map_iff NNReal.continuous_coe.measurable.aemeasurable measurableSet_Ici).mpr (ae_of_all _ NNReal.coe_nonneg)
  finiteMean := (integrable_map_measure (by fun_prop) NNReal.continuous_coe.measurable.aemeasurable).mpr finiteMean

noncomputable def embedded (k : ℕ) (r : ℝ≥0) (D : PeriodLaw) : Matrix (Level k) (Level k) ℝ :=
  fun x y => (birth k r).terminal D (start x) y

theorem embedded_eq (r : ℝ≥0) (B : Measure ℝ≥0) [IsProbabilityMeasure B]
    (hm : Integrable (fun x : ℝ≥0 => (x:ℝ)) B) (x y : Level k) :
    embedded k r (serviceLaw B hm) x y=(transition k B r x).real {y} := by
  rw [embedded,ConservativeGenerator.terminal_entry]
  change (∫ t : ℝ,exp (t • (birth k r).G) (start x) y ∂B.map (fun u : ℝ≥0 => (u:ℝ)))=_
  rw [integral_map NNReal.continuous_coe.measurable.aemeasurable]
  · simp_rw [birth_law]
    let f := ({y}:Set (Level k)).indicator (fun _ => (1:ℝ))
    let F := fun a => f (next k x a)
    have h (s : ℝ≥0) : ((poissonMeasure (r*s)).map (fill (start x))).real {y}=
        ∫ a,F a ∂Probability.Randomization.arrivals r s := by
      rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton y)]
      exact (integral_indicator_one (Measurable.of_discrete (f := fill (start x)) (measurableSet_singleton y))).symm
    simp_rw [h]
    have mf : MeasurableSet (next k x ⁻¹' {y}) := Measurable.of_discrete (measurableSet_singleton y)
    have hi : Integrable F (Probability.Randomization.arrivals r ∘ₘ B) := (integrable_const (1:ℝ)).indicator mf
    rw [← Probability.Randomization.expectation B _ hi]
    change (∫ a,(next k x ⁻¹' {y}).indicator (fun _ => (1:ℝ)) a ∂_) = _
    exact (integral_indicator_one mf).trans (map_measureReal_apply Measurable.of_discrete (measurableSet_singleton y)).symm
  · exact (((continuous_apply y).comp ((continuous_apply (start x)).comp (birth k r).exp_continuous)).measurable).aestronglyMeasurable

theorem departure_exists (r : ℝ≥0) (D : PeriodLaw) :
    ∃ p : Level k → ℝ,(∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧ p ᵥ* embedded k r D=p :=
  FiniteInvariant.stationary_row _ (fun i => ((birth k r).terminal_stochastic D (start i)).1)
    (fun i => ((birth k r).terminal_stochastic D (start i)).2)

end LeanQueueingTheory.Queue.FiniteMG1

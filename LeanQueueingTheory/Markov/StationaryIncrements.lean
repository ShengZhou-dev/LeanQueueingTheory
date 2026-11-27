import LeanQueueingTheory.Markov.StationaryTests

/-! # Testing stationarity with a function of uniformly bounded increments -/
namespace LeanQueueingTheory.Markov.BoundedEvents
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal
variable {E L : Type*} [Fintype L] [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  (J : BoundedEvents E L)

omit [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] in
theorem generator_bound (f : E → ℝ) {c : ℝ} (hc : 0≤c)
    (step : ∀ i l,|f (J.move i l)-f i|≤c) (i : E) : |J.generator f i|≤J.speed*c := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ l,(J.rate i l:ℝ)*c := Finset.sum_le_sum fun l _ => by
      rw [abs_mul,abs_of_nonneg (J.rate i l).coe_nonneg]; exact mul_le_mul_of_nonneg_left (step i l) (J.rate i l).coe_nonneg
    _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast J.bound i) hc

theorem invariant_increment (π : Measure E) [IsProbabilityMeasure π] (inv : J.kernel.Invariant π)
    (f : E → ℝ) (hn : ∀ i,0≤f i) {c : ℝ} (hc : 0≤c) (step : ∀ i l,|f (J.move i l)-f i|≤c) :
    ∫ i,J.generator f i ∂π=0 := by
  let clip (n : ℕ) (i : E):=min (f i) (n:ℝ)
  have zero (n : ℕ) : ∫ i,J.generator (clip n) i ∂π=0 := J.invariant_test π inv _ <|
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable n (ae_of_all _ fun i => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hn i) (Nat.cast_nonneg n))]; exact min_le_right ..)
  have bound (n : ℕ) (i : E) : ‖J.generator (clip n) i‖≤J.speed*c := by
    rw [Real.norm_eq_abs]
    apply J.generator_bound _ hc _ i
    intro x l
    have a:=abs_min_sub_min_le_max (f (J.move x l)) (n:ℝ) (f x) (n:ℝ)
    simpa [clip] using a.trans (max_le (step x l) (by simpa using hc))
  have val (i : E) : Tendsto (fun n => J.generator (clip n) i) atTop (𝓝 (J.generator f i)) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨m,hm⟩:=exists_nat_ge (f i+c)
    filter_upwards [eventually_ge_atTop m] with n h
    have high : f i+c≤n := hm.trans (by exact_mod_cast h)
    have eq (l : L) : clip n (J.move i l)=f (J.move i l) := min_eq_left (by linarith [(abs_le.mp (step i l)).2])
    simp only [generator,eq,show clip n i=f i from min_eq_left (by linarith)]
  have lim:=tendsto_integral_of_dominated_convergence (μ := π) (F := fun n => J.generator (clip n))
    (fun _ => (J.speed:ℝ)*c) (fun _ => Measurable.of_discrete.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (bound n)) (ae_of_all _ val)
  simp_rw [zero] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds

end LeanQueueingTheory.Markov.BoundedEvents

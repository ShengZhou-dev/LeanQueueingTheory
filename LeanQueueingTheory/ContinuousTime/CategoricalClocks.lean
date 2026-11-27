import LeanQueueingTheory.Probability.CategoricalPoisson
import LeanQueueingTheory.ContinuousTime.PoissonRouting

/-! # Splitting one Poisson stream into independent labeled clocks -/
namespace LeanQueueingTheory.ContinuousTime.CategoricalClocks
open MeasureTheory ProbabilityTheory Set Filter
open LeanQueueingTheory.Probability Categorical IidSequence
open scoped NNReal ENNReal
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace L] [MeasurableSingletonClass L]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (p : PMF L)
  (N : CountPath Ω) {r : ℝ≥0} (clock : IsPoissonProcess N r P)

def stream (i : L) (t : ℝ≥0) (z : Ω × (ℕ → L)) := tally (N t z.1) z.2 i

omit [IsProbabilityMeasure P] in
include clock in
theorem measurable_stream (i : L) (t : ℝ≥0) : Measurable (stream N i t) := by
  let f := fun z : ℕ × (ℕ → L) => tally z.1 z.2 i
  have hm : Measurable f := measurable_from_prod_countable_right (fun n => (measurable_pi_apply i).comp (measurable_tally n))
  exact hm.comp (((clock.measurable t).comp measurable_fst).prodMk measurable_snd)

omit [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L] [IsProbabilityMeasure P] in
include clock in
theorem difference (i : L) (z : Ω × (ℕ → L)) {a b : ℝ≥0} (h : a≤b) :
    stream N i b z-stream N i a z = tally (N b z.1-N a z.1) (suffix (N a z.1) z.2) i := by
  have m : N a z.1 ≤ N b z.1 := clock.monotone z.1 h
  unfold stream
  conv_lhs => lhs; rw [show N b z.1 = N a z.1 + (N b z.1-N a z.1) by omega,tally_add]
  omega

omit [IsProbabilityMeasure P] in
include clock in
theorem grid {k : ℕ} (t : Fin (k+1) → ℝ≥0) (ht : Monotone t) :
    HasLaw (fun z (j : Fin k) i => gridCounts (stream N i) t z j)
      (Measure.pi (fun j : Fin k => productLaw p (r*(t j.succ-t j.castSucc)))) (P.prod (marks p)) := by
  let V := fun (z : Ω × (ℕ → L)) (j : Fin k) i => gridCounts (stream N i) t z j
  have hm : Measurable V := measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun i =>
    (measurable_stream N clock i _).sub (measurable_stream N clock i _)
  refine ⟨hm.aemeasurable,Measure.ext_of_singleton fun v => ?_⟩
  let h := fun (j : Fin k) (n : ℕ) => counts p n {v j}
  have part (w : Ω) : marks p (Prod.mk w ⁻¹' (V ⁻¹' {v})) =
      ∏ j, h j (gridCounts N t w j) := by
    let u := fun j => N (t j) w
    have ord : Monotone u := (clock.monotone w).comp ht
    have eq : Prod.mk w ⁻¹' (V ⁻¹' {v}) =
        {s | ∀ j : Fin k, tally (u j.succ-u j.castSucc) (suffix (u j.castSucc) s) = v j} := by
      ext s; change V (w,s)=v ↔ _
      rw [funext_iff]
      apply forall_congr'; intro j
      have e : V (w,s) j = tally (u j.succ-u j.castSucc) (suffix (u j.castSucc) s) :=
        funext fun i => difference N clock i (w,s) (ht j.castSucc_le_succ)
      rw [e]
    rw [eq]; exact IidBlocks.block_masses tally _ _ measurable_tally (tally_tail p) u ord v
  have ind := (clock.independent_increments k t ht).comp h (fun _ => Measurable.of_discrete)
  have hi (j : Fin k) : Measurable (fun w => h j (gridCounts N t w j)) :=
    (Measurable.of_discrete (f := h j)).comp ((clock.measurable (t j.succ)).sub (clock.measurable (t j.castSucc)))
  rw [Measure.map_apply hm (measurableSet_singleton _),Measure.prod_apply (hm (measurableSet_singleton _))]
  simp_rw [part]
  have fact := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun j w => h j (gridCounts N t w j)) ind hi
  rw [fact,Measure.pi_singleton]
  apply Finset.prod_congr rfl; intro j _
  exact ((clock.increment_law _ _ (ht j.castSucc_le_succ)).lintegral_comp
    (f := h j) Measurable.of_discrete.aemeasurable).trans (poisson_mixture p _ _)

omit [IsProbabilityMeasure P] in
include clock in
theorem grid_by_label {k : ℕ} (t : Fin (k+1) → ℝ≥0) (ht : Monotone t) :
    HasLaw (fun z i => gridCounts (stream N i) t z)
      (Measure.pi (fun i => Measure.pi (fun j : Fin k => Poisson.countLaw (parameter p r i)
        (t j.succ-t j.castSucc)))) (P.prod (marks p)) := by
  have joint := grid p N clock t ht
  have ht' := (countArray_transpose_law (fun (j : Fin k) i =>
    poissonMeasure (parameter p (r*(t j.succ-t j.castSucc)) i))).comp joint
  have coeff (u v : ℝ≥0) : r*u*v = (r*v)*u := mul_right_comm ..
  simpa only [parameter,Poisson.countLaw,Function.comp_def,coeff (t _-t _) _] using ht'

include clock in
theorem processes (i : L) : IsPoissonProcess (stream N i) (parameter p r i) (P.prod (marks p)) := by
  apply process_of_grid (measurable_stream N clock i)
  · intro z; simp [stream,clock.zero,tally]
  · intro z a b hab
    have m : N a z.1 ≤ N b z.1 := clock.monotone z.1 hab
    change tally (N a z.1) z.2 i ≤ tally (N b z.1) z.2 i
    conv_rhs => rw [show N b z.1=N a z.1+(N b z.1-N a z.1) by omega,tally_add]
    omega
  · intro z t
    exact ((continuous_of_discreteTopology (f := fun n => tally n z.2 i)).continuousAt).comp_continuousWithinAt
      (clock.rightContinuous z.1 t)
  · intro k t ht
    exact (measurePreserving_eval _ i).hasLaw.comp (grid_by_label p N clock t ht)

end LeanQueueingTheory.ContinuousTime.CategoricalClocks

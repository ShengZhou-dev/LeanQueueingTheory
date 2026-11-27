import LeanQueueingTheory.Markov.UniformizedGrid
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # The full trajectory law of a chain driven by independent proposals -/
namespace LeanQueueingTheory.Markov.MarkedChain
open MeasureTheory ProbabilityTheory Set RandomMapChain
open scoped NNReal ENNReal
variable {E M : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  [MeasurableSpace M] (step : E → M → E) (hs : ∀ i, Measurable (step i))
  (μ : Measure M) [IsProbabilityMeasure μ] (K : Kernel E E) [IsMarkovKernel K]
  (row : ∀ i, HasLaw (step i) (K i) μ)

private def shift {m : ℕ} (v : Fin (m+1) → E) (x : E) : Fin (m+1) → E := Fin.cons x (Fin.init v)
private def record (m : ℕ) (v : Fin (m+1) → E) (u : M) := shift v (step (v 0) u)

omit [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] [MeasurableSpace M] in
private theorem recorded (m k : ℕ) (i : E) (w : ℕ → M) (j : Fin (m+1)) (h : j.val≤k) :
    after (record step m) k (fun _ => i) w j = after step (k-j.val) i w := by
  induction k generalizing j with
  | zero => simp [after]
  | succ k ih =>
    rw [after_succ_last]
    cases j using Fin.cases with
    | zero =>
      change step (after (record step m) k (fun _ => i) w 0) (w k) = after step (k+1-0) i w
      rw [ih 0 (Nat.zero_le _),Fin.val_zero,Nat.sub_zero,Nat.sub_zero,after_succ_last]
    | succ j =>
      change after (record step m) k (fun _ => i) w j.castSucc = after step (k+1-(j.val+1)) i w
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih j.castSucc (Nat.le_of_succ_le_succ h)

private noncomputable def historyKernel (m : ℕ) : Kernel (Fin (m+1) → E) (Fin (m+1) → E) where
  toFun v := (K (v 0)).map (shift v)
  measurable' := Measurable.of_discrete

omit [IsMarkovKernel K] in
include hs row in
private theorem sampled (s : Finset ℕ) (i : E) :
    let m := s.sup id
    let get := fun (v : Fin (m+1) → E) (j : s) => v ⟨m-j.val,by omega⟩
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun w j => after step (j : s).val i w) =
      (((historyKernel K m)^m) (fun _ => i)).map get := by
  intro m get
  have hr (v : Fin (m+1) → E) : HasLaw (record step m v) (historyKernel K m v) μ := by
    exact (show HasLaw (shift v) ((K (v 0)).map (shift v)) (K (v 0)) from
      ⟨Measurable.of_discrete.aemeasurable,rfl⟩).comp (row (v 0))
  have hrm (v : Fin (m+1) → E) : Measurable (record step m v) := Measurable.of_discrete.comp (hs (v 0))
  have hh := kernel_law (record step m) hrm μ (historyKernel K m) hr m (fun _ => i)
  have hh' := (show HasLaw get ((((historyKernel K m)^m) (fun _ => i)).map get) (((historyKernel K m)^m) (fun _ => i)) from
    ⟨Measurable.of_discrete.aemeasurable,rfl⟩).comp hh
  apply HasLaw.map_eq (hh'.congr (Filter.Eventually.of_forall fun w => ?_))
  funext j
  have le : j.val ≤ m := Finset.le_sup (f := id) j.property
  change after step j.val i w = after (record step m) m (fun _ => i) w ⟨m-j.val,by omega⟩
  rw [recorded step m m i w _ (Nat.sub_le ..)]
  congr 1; exact (Nat.sub_sub_self le).symm

include hs row in
theorem trajectory_law (i : E) :
    HasLaw (fun w n => after step n i w) ((law K).map (fun w n => state n i w))
      (Measure.infinitePi (fun _ : ℕ => μ)) := by
  have hm := measurable_pi_iff.mpr (fun n => measurable_after_of_countable_states step hs n i)
  have hM := measurable_pi_iff.mpr (fun n => measurable_state n i)
  refine ⟨hm.aemeasurable,(isProjectiveLimit_map hm.aemeasurable).unique ?_⟩
  intro s
  rw [(isProjectiveLimit_map (P := law K) hM.aemeasurable) s]
  exact (sampled (fun x (f : E → E) => f x) (fun x => measurable_pi_apply x) (rowMaps K) K
    (fun x => (measurePreserving_eval_infinitePi (fun x => K x) x).hasLaw) s i).trans
      (sampled step hs μ K row s i).symm

include hs row in
theorem driven_grid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (clock : ContinuousTime.IsPoissonProcess N r P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (h0 : t 0=0) (i : E) (D : List (Set E)) :
    (P.prod (Measure.infinitePi (fun _ : ℕ => μ))) {z | ∀ j (h : j<D.length),
      after step (N (t (j+1)) z.1) i z.2 ∈ D[j]} =
      Uniformization.cylinderProbability K (fun j => Probability.Poisson.countLaw r (t (j+1)-t j)) i D := by
  let F := {z : Ω × (ℕ → E) | ∀ j (h : j<D.length), z.2 (N (t (j+1)) z.1) ∈ D[j]}
  have hF : MeasurableSet F := by
    unfold F; rw [Set.ofPred_forall]; apply MeasurableSet.iInter; intro j
    rw [Set.ofPred_forall]; apply MeasurableSet.iInter; intro hj
    have ev : Measurable (fun z : ℕ × (ℕ → E) => z.2 z.1) :=
      measurable_from_prod_countable_right (fun n => measurable_pi_apply n)
    exact (ev.comp (((clock.measurable _).comp measurable_fst).prodMk measurable_snd)) MeasurableSet.of_discrete
  have hh := trajectory_law step hs μ K row i
  have mp := (MeasurePreserving.id P).prod (hh.measurePreserving (measurable_pi_iff.mpr
    (fun n => measurable_after_of_countable_states step hs n i)))
  have mq := (MeasurePreserving.id P).prod (show MeasurePreserving (fun w n => state n i w) (law K)
    ((law K).map (fun w n => state n i w)) from ⟨measurable_pi_iff.mpr (fun n => measurable_state n i),rfl⟩)
  exact (mp.hasLaw.measure_eq (p := fun z => z ∈ F) hF).trans
    ((mq.hasLaw.measure_eq (p := fun z => z ∈ F) hF).symm.trans (Uniformization.path_grid K clock t ht h0 i D))

end LeanQueueingTheory.Markov.MarkedChain

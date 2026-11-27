import LeanQueueingTheory.Probability.CramerSample
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-! # The stationary workload from the entire past of an iid input

Time is indexed by the integers. Each update adds the next input, subtracts
capacity, and reflects at zero. Negative mean drift ensures that the supremum
over past excursions is attained at a finite horizon almost surely.
-/
namespace LeanQueueingTheory.Queue.BackwardWorkload
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
abbrev paths (μ : Measure ℝ) [IsProbabilityMeasure μ] := Measure.infinitePi (fun _ : ℤ => μ)
def past (k : ℤ) (i : ℕ) (u : ℤ → ℝ) := u (k-1-i)
def block (C : ℝ) (k : ℤ) (n : ℕ) (u : ℤ → ℝ) := (∑ i ∈ Finset.range n, past k i u) - (n:ℝ)*C
def level (C : ℝ) (k : ℤ) (u : ℤ → ℝ) := ⨆ n, block C k n u
@[fun_prop] theorem measurable_past (k : ℤ) (i : ℕ) : Measurable (past k i) := measurable_pi_apply _
@[fun_prop] theorem measurable_block (C k n) : Measurable (block C k n) := by unfold block; fun_prop
@[fun_prop] theorem measurable_level (C k) : Measurable (level C k) :=
  Measurable.iSup (measurable_block C k)
@[simp] theorem block_zero (C k u) : block C k 0 u = 0 := by simp [block]
theorem block_step (C k n u) : block C (k+1) (n+1) u = block C k n u + u k - C := by
  simp only [block,Finset.sum_range_succ',past,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Nat.cast_zero,sub_zero]
  have idx (i : ℕ) : k-((i:ℤ)+1) = k-1-i := by ring
  simp only [idx]; ring

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
theorem past_law (k i) : HasLaw (past k i) μ (paths μ) := (measurePreserving_eval_infinitePi (fun _ : ℤ => μ) (k-1-i)).hasLaw
theorem past_indep (k : ℤ) : iIndepFun (past k) (paths μ) := by
  exact (iIndepFun_infinitePi (P := fun _ : ℤ => μ) (X := fun _ => id) (by fun_prop)).precomp (g := fun i : ℕ => k-1-(i:ℤ))
    (show Function.Injective (fun i : ℕ => k-1-(i:ℤ)) by intro i j h; dsimp at h; omega)

/-- The law of the whole two-sided level process is invariant under every
integer time translation. -/
theorem stationary (C : ℝ) (j : ℤ) :
    (paths μ).map (fun u k => level C (k+j) u) = (paths μ).map (fun u k => level C k u) := by
  let shift := fun (u : ℤ → ℝ) (i : ℤ) => u (i+j)
  have mp : MeasurePreserving shift (paths μ) (paths μ) :=
    ⟨by dsimp [shift]; fun_prop,Measure.map_infinitePi_infinitePi_of_inj (add_left_injective j)⟩
  have eq (u k) : level C (k+j) u = level C k (shift u) := by
    unfold level block past shift
    simp only [show ∀ i : ℕ, k+j-1-(i:ℤ) = k-1-i+j by intro; ring]
  simp_rw [eq]
  exact (Measure.map_map (g := fun u k => level C k u) (by fun_prop) mp.measurable).symm.trans
    (congrArg _ mp.map_eq)

theorem drift {C : ℝ} (hi : Integrable id μ) (hC : (∫ u, u ∂μ) < C) (k : ℤ) :
    ∀ᵐ u ∂paths μ, Tendsto (fun n => block C k n u) atTop atBot := by
  have law := past_law (μ := μ) k 0
  have strong := strong_law_ae_real (past k)
    ((measurePreserving_eval_infinitePi (fun _ : ℤ => μ) _).integrable_comp_of_integrable hi)
    (fun _ _ h => (past_indep k).indepFun h) (fun i => (past_law k i).identDistrib law)
  have mean : (∫ u, past k 0 u ∂paths μ) = ∫ u, u ∂μ := law.integral_comp (f := id) hi.aestronglyMeasurable
  rw [mean] at strong
  filter_upwards [strong] with u hu
  apply ((hu.sub_const C).neg_mul_atTop (sub_neg.mpr hC) (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold block; field_simp

theorem attained_of_drift {f : ℕ → ℝ} (hf : Tendsto f atTop atBot) :
    ∃ k, (⨆ n, f n) = f k ∧ ∀ n, f n ≤ f k := by
  obtain ⟨N,hN⟩ := (hf.eventually_le_atBot (f 0)).exists_forall_of_atTop
  obtain ⟨k,_,hk⟩ := exists_max_image _ f (finite_le_nat N) ⟨N,show N ≤ N from le_rfl⟩
  have h (n) : f n ≤ f k := (le_total n N).elim (hk n) (fun hn => (hN n hn).trans (hk _ (Nat.zero_le _)))
  exact ⟨k, le_antisymm (ciSup_le h) (le_ciSup ⟨f k,forall_mem_range.mpr h⟩ k),h⟩

theorem recursion {C : ℝ} (hi : Integrable id μ) (hC : (∫ u, u ∂μ) < C) (k : ℤ) :
    ∀ᵐ u ∂paths μ, level C (k+1) u = max 0 (level C k u + u k - C) := by
  filter_upwards [drift hi hC k,drift hi hC (k+1)] with u old next
  obtain ⟨i,hi',oldMax⟩ := attained_of_drift old
  obtain ⟨j,hj,nextMax⟩ := attained_of_drift next
  change level C k u = _ at hi'
  change level C (k+1) u = _ at hj
  rw [hj,hi']
  apply le_antisymm
  · cases j with
    | zero => simp
    | succ n => rw [block_step]; exact (by linarith [oldMax n] : _ ≤ block C k i u+u k-C).trans (le_max_right _ _)
  · apply max_le
    · simpa only [block_zero] using nextMax 0
    · simpa only [block_step] using nextMax (i+1)

theorem overflow {C : ℝ} (hi : Integrable id μ) (hC : (∫ u, u ∂μ) < C) (k : ℤ) (q : ℝ) :
    paths μ {u | q ≤ level C k u} = paths μ (⋃ n, {u | q ≤ block C k n u}) := by
  apply measure_congr
  filter_upwards [drift hi hC k] with u hu
  obtain ⟨i,e,h⟩ := attained_of_drift hu
  change level C k u = _ at e
  apply propext
  change (q ≤ level C k u) ↔ u ∈ ⋃ n, {u | q ≤ block C k n u}
  simp only [mem_iUnion,mem_ofPred_eq,e]
  exact ⟨fun hq => ⟨i,hq⟩,fun ⟨n,hn⟩ => hn.trans (h n)⟩

end
end LeanQueueingTheory.Queue.BackwardWorkload

import LeanQueueingTheory.Probability.IidSequence

/-! # Observations on successive blocks of an iid mark sequence -/
namespace LeanQueueingTheory.Probability.IidBlocks
open MeasureTheory ProbabilityTheory Set IidSequence
variable {M X : Type*} (tally : ℕ → (ℕ → M) → X)
variable [MeasurableSpace M] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure M) [IsProbabilityMeasure μ] (D : ℕ → Measure X)
    (measurable_tally : ∀ n, Measurable (tally n))
    (tail : ∀ n, HasLaw (fun w => (tally n w,suffix n w))
      ((D n).prod (Measure.infinitePi (fun _ : ℕ => μ))) (Measure.infinitePi (fun _ : ℕ => μ)))

omit [MeasurableSpace M] [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem shift_back {d u v : ℕ} (h : d ≤ u) (w : ℕ → M) :
    tally (v-u) (suffix u w) = tally ((v-d)-(u-d)) (suffix (u-d) (suffix d w)) := by
  rw [tsub_tsub_tsub_cancel_right h]
  congr 1
  funext j
  change w (u+j) = w (d+((u-d)+j))
  congr 1
  omega

include measurable_tally tail in
/-- Observations in consecutive blocks have their product law, including
empty blocks and an arbitrary starting position. -/
theorem block_masses {n : ℕ} (t : Fin (n+1) → ℕ) (ht : Monotone t) (a : Fin n → X) :
    Measure.infinitePi (fun _ : ℕ => μ) {w | ∀ j, tally (t j.succ - t j.castSucc) (suffix (t j.castSucc) w) = a j} =
      ∏ j, D (t j.succ-t j.castSucc) {a j} := by
  let block := fun (u v : ℕ) (w : ℕ → M) => tally (v-u) (suffix u w)
  have hanch (k : ℕ) (u : Fin (k+1) → ℕ) (hu : Monotone u) (h0 : u 0 = 0) (b : Fin k → X) :
      Measure.infinitePi (fun _ : ℕ => μ) {w | ∀ j, block (u j.castSucc) (u j.succ) w = b j} = ∏ j, D (u j.succ-u j.castSucc) {b j} := by
    induction k with
    | zero => simp
    | succ k ih =>
      let d := u 1
      let v := fun j : Fin (k+1) => u j.succ - d
      let B := {w | ∀ j : Fin k, block (v j.castSucc) (v j.succ) w = b j.succ}
      have hB : MeasurableSet B := by
        unfold B
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter (fun j => ((measurable_tally _).comp (measurable_suffix _)) (measurableSet_singleton _))
      have hv : Monotone v := fun _ _ h => Nat.sub_le_sub_right (hu (Fin.succ_le_succ_iff.mpr h)) _
      have hv0 : v 0 = 0 := Nat.sub_self _
      have shift (j : Fin k) (w : ℕ → M) :
          block (u j.succ.castSucc) (u j.succ.succ) w = block (v j.castSucc) (v j.succ) (suffix d w) := by
        have hle : d ≤ u j.castSucc.succ := hu (show (1:ℕ) ≤ j.val+1 by omega)
        exact shift_back tally hle w
      have eq : {w | ∀ j, block (u j.castSucc) (u j.succ) w = b j} =
          (fun w => (tally d w,suffix d w)) ⁻¹' ({b 0} ×ˢ B) := by
        ext w
        have head : block (u (0 : Fin (k+1)).castSucc) (u (0 : Fin (k+1)).succ) w = tally d w := by
          change tally (d-u 0) (suffix (u 0) w) = _
          rw [h0,Nat.sub_zero]
          exact congrArg (tally d) (funext (fun j => congrArg w (Nat.zero_add j)))
        change (∀ j : Fin (k+1), _) ↔ tally d w = b 0 ∧ ∀ j : Fin k, _
        constructor
        · intro h
          exact ⟨head ▸ h 0,fun j => shift j w ▸ h j.succ⟩
        · rintro ⟨h,hs⟩ j
          cases j using Fin.cases with
          | zero => exact head.trans h
          | succ j => exact (shift j w).trans (hs j)
      rw [eq]
      calc
        _ = ((D d).prod (Measure.infinitePi (fun _ : ℕ => μ))) ({b 0} ×ˢ B) := (tail d).measure_eq ((measurableSet_singleton _).prod hB)
        _ = _ := by
          rw [Measure.prod_prod,show Measure.infinitePi (fun _ : ℕ => μ) B = _ from ih v hv hv0 (fun j => b j.succ),Fin.prod_univ_succ]
          congr 1
          · change _ = D (d-u 0) _
            rw [h0,Nat.sub_zero]
          · apply Finset.prod_congr rfl
            intro j _
            have hle : d ≤ u j.castSucc.succ := hu (show (1:ℕ) ≤ j.val+1 by omega)
            change D ((u j.succ.succ-d)-(u j.castSucc.succ-d)) _ = _
            rw [tsub_tsub_tsub_cancel_right hle]
            rfl
  let v := fun j => t j - t 0
  let B := {w | ∀ j, block (v j.castSucc) (v j.succ) w = a j}
  have hB : MeasurableSet B := by
    unfold B
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun j => ((measurable_tally _).comp (measurable_suffix _)) (measurableSet_singleton _))
  have eq : {w | ∀ j, block (t j.castSucc) (t j.succ) w = a j} = suffix (t 0) ⁻¹' B := by
    ext w
    apply forall_congr'
    intro j
    have hle := ht (Fin.zero_le j.castSucc)
    change (tally _ _ = _) ↔ tally _ _ = _
    rw [shift_back tally (v := t j.succ) hle w]
  change Measure.infinitePi (fun _ : ℕ => μ) {w | ∀ j, block (t j.castSucc) (t j.succ) w = a j} = _
  rw [eq]
  calc
    _ = Measure.infinitePi (fun _ : ℕ => μ) B := (suffix_law _ _).measure_eq hB
    _ = _ := by
      rw [show Measure.infinitePi (fun _ : ℕ => μ) B = _ from hanch n v (fun _ _ h => Nat.sub_le_sub_right (ht h) _) (Nat.sub_self _) a]
      apply Finset.prod_congr rfl
      intro j _
      rw [show v j.succ-v j.castSucc = t j.succ-t j.castSucc from tsub_tsub_tsub_cancel_right (ht (Fin.zero_le _))]

end LeanQueueingTheory.Probability.IidBlocks

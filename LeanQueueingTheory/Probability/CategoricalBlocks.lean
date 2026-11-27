import LeanQueueingTheory.Probability.IidBlocks
import LeanQueueingTheory.Probability.PoissonMoments

/-! # Counts of each label in a block of iid categorical marks -/
namespace LeanQueueingTheory.Probability.Categorical
open MeasureTheory ProbabilityTheory Set IidSequence
open scoped NNReal ENNReal
variable {L : Type*} [Fintype L] [DecidableEq L]

def tally (n : ℕ) (w : ℕ → L) (i : L) :=
  ∑ j ∈ Finset.range n, if w j=i then 1 else 0

theorem total (n : ℕ) (w : ℕ → L) : ∑ i, tally n w i = n := by
  unfold tally; rw [Finset.sum_comm]; simp

def previous (v : L → ℕ) (i : L) := Function.update v i (v i-1)

theorem previous_total (v : L → ℕ) (i : L) (hi : 0<v i) :
    (∑ j, previous v i j)+1 = ∑ j, v j := by
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),←Finset.sum_erase_add _ v (Finset.mem_univ i)]
  have e : (∑ j ∈ Finset.univ.erase i, previous v i j) = ∑ j ∈ Finset.univ.erase i, v j :=
    Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [e]; simp only [previous,Function.update_self]; omega

omit [Fintype L] in
theorem tally_add (a b : ℕ) (w : ℕ → L) (i : L) :
    tally (a+b) w i = tally a w i+tally b (suffix a w) i := by
  simp only [tally,Finset.sum_range_add,suffix]; rfl

omit [Fintype L] in
theorem head (d : ℕ) (j : L) (w : ℕ → L) (i : L) :
    tally (d+1) (prepend j w) i = tally d w i + if j=i then 1 else 0 := by
  simp only [tally,Finset.sum_range_succ',prepend]; rfl

variable [MeasurableSpace L] [MeasurableSingletonClass L] (p : PMF L)
noncomputable abbrev marks := Measure.infinitePi (fun _ : ℕ => p.toMeasure)
noncomputable def counts (d : ℕ) := (marks p).map (tally d)

theorem measurable_tally (n : ℕ) : Measurable (tally (L := L) n) := by
  apply measurable_pi_iff.mpr
  intro i; apply Finset.measurable_sum
  intro j _; exact measurable_const.ite (measurableSet_eq_fun (measurable_pi_apply j) measurable_const) measurable_const

instance (n : ℕ) : IsProbabilityMeasure (counts p n) :=
  Measure.isProbabilityMeasure_map (measurable_tally n).aemeasurable

theorem tally_law (n : ℕ) : HasLaw (tally n) (counts p n) (marks p) :=
  ⟨(measurable_tally n).aemeasurable,rfl⟩

theorem tally_tail (n : ℕ) : HasLaw (fun w : ℕ → L => (tally n w,suffix n w))
    ((counts p n).prod (marks p)) (marks p) := by
  let t := fun (v : Fin n → L) (i : L) => ∑ j, if v j=i then 1 else 0
  have e : (t ∘ (fun w : ℕ → L => fun j : Fin n => w j)) = tally n := by
    funext w i; exact Fin.sum_univ_eq_sum_range (fun j => if w j=i then 1 else 0) n
  have ind := (prefix_indep_suffix p.toMeasure n).comp (Measurable.of_discrete (f := t)) measurable_id
  rw [e] at ind
  exact ind.hasLaw_prod (tally_law p n) (suffix_law _ n)

omit [Fintype L] [MeasurableSingletonClass L] in
theorem zero_counts : counts p 0 = Measure.dirac (0 : L → ℕ) := by
  have e : tally (L := L) 0 = fun _ => 0 := by ext w i; simp [tally]
  simp [counts,e]

theorem counts_support (d : ℕ) (v : L → ℕ) (h : ∑ i, v i ≠ d) : counts p d {v} = 0 := by
  have e : (tally d) ⁻¹' {v} = ∅ := by
    ext w; change tally d w=v ↔ False
    exact ⟨fun eq => h (eq ▸ total d w),False.elim⟩
  rw [counts,Measure.map_apply (measurable_tally d) (measurableSet_singleton _),e,measure_empty]

theorem counts_succ (d : ℕ) (v : L → ℕ) :
    (counts p (d+1)).real {v} = ∑ i, if 0<v i then
      (p i).toReal * (counts p d).real {previous v i} else 0 := by
  let F := fun z : L × (ℕ → L) => tally (d+1) (prepend z.1 z.2)
  have hf : Measurable F := (measurable_tally _).comp measurable_prepend
  have hl := (tally_law p (d+1)).comp (prepend_law p.toMeasure)
  have e : (counts p (d+1)).real {v} = (p.toMeasure.prod (marks p)).real (F ⁻¹' {v}) :=
    (hl.measureReal_eq (p := fun u => u=v) (measurableSet_singleton _)).symm
  rw [e,measureReal_def,Measure.prod_apply (hf (measurableSet_singleton _)),lintegral_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro i _
    have pre (h : 0<v i) : Prod.mk i ⁻¹' (F ⁻¹' {v}) = tally d ⁻¹' {previous v i} := by
      ext w
      change tally (d+1) (prepend i w)=v ↔ tally d w=previous v i
      constructor <;> intro eq <;> funext j <;> have hj := congrFun eq j <;>
        by_cases hij : j=i
      · subst j; simp [head] at hj; simp [previous]; omega
      · simpa [head,previous,Function.update,hij,Ne.symm hij] using hj
      · subst j; simp only [previous,Function.update_self] at hj
        rw [head,if_pos rfl]; omega
      · rw [head,if_neg (Ne.symm hij),add_zero]; simpa [previous,Function.update,hij] using hj
    by_cases h : 0<v i
    · rw [if_pos h,pre h,←Measure.map_apply (measurable_tally d) (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),ENNReal.toReal_mul,mul_comm]
      rfl
    · have empty : Prod.mk i ⁻¹' (F ⁻¹' {v}) = ∅ := by
        ext w; change tally (d+1) (prepend i w)=v ↔ False
        exact ⟨fun eq => by have hi := congrFun eq i; rw [head,if_pos rfl] at hi; omega,False.elim⟩
      simp [h,empty]
  · intro i _; exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

end LeanQueueingTheory.Probability.Categorical

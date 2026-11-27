import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.HasLaw

/-! # Splitting an iid sequence into a prefix and an independent fresh tail -/
namespace LeanQueueingTheory.Probability.IidSequence
open MeasureTheory ProbabilityTheory Set
variable {α : Type*} [MeasurableSpace α]

def suffix (n : ℕ) (w : (ℕ → α)) : (ℕ → α) := fun j => w (n+j)

def prepend (x : α) (w : (ℕ → α)) : (ℕ → α)
  | 0 => x
  | n+1 => w n

@[fun_prop] theorem measurable_suffix (n : ℕ) : Measurable (suffix (α := α) n) :=
  measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)

@[fun_prop] theorem measurable_prepend : Measurable (fun z : α × (ℕ → α) => prepend z.1 z.2) := by
  apply measurable_pi_iff.mpr
  rintro (_ | j)
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

theorem suffix_law_family (μ : ℕ → Measure α) [∀ j, IsProbabilityMeasure (μ j)] (n : ℕ) : HasLaw (suffix n) (Measure.infinitePi (fun j => μ (n+j))) (Measure.infinitePi μ) := by
  exact ⟨(measurable_suffix n).aemeasurable, Measure.map_infinitePi_infinitePi_of_inj
    (P := μ) (f := fun j => n+j) (fun _ _ => Nat.add_left_cancel)⟩

/-- Functions of coordinates strictly before index n are independent of the
whole tail beginning at n. The prefix may be empty. -/
theorem prefix_indep_suffix_family (μ : ℕ → Measure α) [∀ j, IsProbabilityMeasure (μ j)] (n : ℕ) :
    IndepFun (fun w : (ℕ → α) => fun i : Fin n => w i) (suffix n) (Measure.infinitePi μ) := by
  let M := fun j : ℕ => MeasurableSpace.comap (fun w : (ℕ → α) => w j) inferInstance
  have hi : iIndep M (Measure.infinitePi μ) := (iIndepFun_infinitePi (P := μ)
    (X := fun _ x => x) (fun _ => measurable_id)).iIndep
  have hd := indep_iSup_of_disjoint (fun j => (measurable_pi_apply j).comap_le) hi
    (Set.disjoint_left.mpr (fun i (ha : i < n) (hb : n ≤ i) => ha.not_ge hb) : Disjoint (Iio n) (Ici n))
  apply (IndepFun_iff_Indep _ _ _).mpr
  apply indep_of_indep_of_le hd
  all_goals
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro i
    rw [MeasurableSpace.comap_comp]
  · exact le_iSup_of_le i.val (le_iSup_of_le i.isLt le_rfl)
  · exact le_iSup_of_le (n+i) (le_iSup_of_le (Nat.le_add_right n i) le_rfl)

theorem suffix_law (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    HasLaw (suffix n) (Measure.infinitePi (fun _ : ℕ => μ)) (Measure.infinitePi (fun _ : ℕ => μ)) :=
  suffix_law_family (fun _ => μ) n

theorem prefix_indep_suffix (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    IndepFun (fun w : ℕ → α => fun j : Fin n => w j) (suffix n) (Measure.infinitePi (fun _ : ℕ => μ)) :=
  prefix_indep_suffix_family (fun _ => μ) n

theorem head_tail_law_family (μ : ℕ → Measure α) [∀ j, IsProbabilityMeasure (μ j)] :
    HasLaw (fun w : ℕ → α => (w 0, suffix 1 w)) ((μ 0).prod (Measure.infinitePi (fun j => μ (1+j))))
      (Measure.infinitePi μ) := by
  have hi := (prefix_indep_suffix_family μ 1).comp (measurable_pi_apply (0 : Fin 1)) measurable_id
  exact hi.hasLaw_prod (measurePreserving_eval_infinitePi μ 0).hasLaw (suffix_law_family μ 1)

theorem head_tail_law (μ : Measure α) [IsProbabilityMeasure μ] :
    HasLaw (fun w : ℕ → α => (w 0, suffix 1 w)) (μ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
      (Measure.infinitePi (fun _ : ℕ => μ)) :=
  head_tail_law_family (fun _ => μ)

theorem prepend_law (μ : Measure α) [IsProbabilityMeasure μ] :
    HasLaw (fun z : α × (ℕ → α) => prepend z.1 z.2) (Measure.infinitePi (fun _ : ℕ => μ)) ((μ).prod (Measure.infinitePi (fun _ : ℕ => μ))) := by
  have whole := head_tail_law μ
  refine ⟨measurable_prepend.aemeasurable, ?_⟩
  rw [← whole.map_eq, Measure.map_map measurable_prepend (by fun_prop)]
  convert (Measure.map_id (μ := Measure.infinitePi (fun _ : ℕ => μ))) using 2
  funext w i
  cases i <;> simp [prepend, suffix, Nat.add_comm]

end LeanQueueingTheory.Probability.IidSequence

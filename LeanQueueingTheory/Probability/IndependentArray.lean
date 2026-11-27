import Mathlib.Probability.HasLaw

/-! # Transposing independent finite arrays of counts

Independent rows whose entries are independent give independent columns. The
proof identifies the actual product law by its singleton masses. This lemma is
used to prove process superposition without assuming independence of the output.
-/
namespace LeanQueueingTheory.Probability
open MeasureTheory ProbabilityTheory

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]

/-- Finite products of discrete probability laws commute under array transpose. -/
theorem countArray_transpose_law (μ : ι → κ → Measure ℕ)
    [∀ i j, IsProbabilityMeasure (μ i j)] :
    HasLaw (fun x : ι → κ → ℕ => fun j i => x i j)
      (Measure.pi (fun j => Measure.pi (fun i => μ i j)))
      (Measure.pi (fun i => Measure.pi (μ i))) := by
  have hm : Measurable (fun x : ι → κ → ℕ => fun j i => x i j) :=
    measurable_pi_iff.mpr (fun j => measurable_pi_iff.mpr
      (fun i => (measurable_pi_apply j).comp (measurable_pi_apply i)))
  refine ⟨hm.aemeasurable, ?_⟩
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  have he : (fun y : ι → κ → ℕ => fun j i => y i j) ⁻¹' {x} =
      {fun i j => x j i} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext i j
      exact congrFun (congrFun h j) i
    · intro h
      subst y
      rfl
  rw [he]
  simp only [Measure.pi_singleton]
  exact Finset.prod_comm

/-- Column independence derived from independent rows and row-wise independence. -/
theorem independent_count_columns {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ι → κ → Ω → ℕ) (μ : ι → κ → Measure ℕ)
    [∀ i j, IsProbabilityMeasure (μ i j)]
    (hrows : iIndepFun (fun i ω j => X i j ω) P)
    (hwithin : ∀ i, iIndepFun (X i) P)
    (hlaw : ∀ i j, HasLaw (X i j) (μ i j) P) :
    iIndepFun (fun j ω i => X i j ω) P := by
  have hjoint := hrows.hasLaw_pi (fun i => (hwithin i).hasLaw_pi (hlaw i))
  have htrans := (countArray_transpose_law μ).fun_comp hjoint
  have hc (j : κ) : HasLaw (fun ω i => X i j ω) (Measure.pi (fun i => μ i j)) P :=
    (measurePreserving_eval (fun j => Measure.pi (fun i => μ i j)) j).hasLaw.fun_comp htrans
  exact (iIndepFun_iff_hasLaw_pi_pi hc).mpr htrans

end LeanQueueingTheory.Probability

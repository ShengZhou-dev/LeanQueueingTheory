import LeanQueueingTheory.Probability.LaplaceUniqueness

/-! # Probability generating functions determine count laws -/
namespace LeanQueueingTheory.Probability
open MeasureTheory Set Real

theorem pgf_ext {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ z ∈ Icc (0:ℝ) 1, ∫ k, z^k ∂μ = ∫ k, z^k ∂ν) : μ = ν := by
  let f := fun n : ℕ => (n:ℝ)
  have mf : Measurable f := measurable_of_countable _
  have pos (P : Measure ℕ) : ∀ᵐ x ∂P.map f, 0 ≤ x :=
    (ae_map_iff mf.aemeasurable measurableSet_Ici).mpr (ae_of_all _ fun k => Nat.cast_nonneg k)
  let := Measure.isProbabilityMeasure_map (μ := μ) mf.aemeasurable
  let := Measure.isProbabilityMeasure_map (μ := ν) mf.aemeasurable
  have eq : μ.map f = ν.map f := by
    apply LaplaceUniqueness.ext (pos μ) (pos ν)
    intro n
    have hz : exp (-(n:ℝ)) ∈ Icc (0:ℝ) 1 := ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))⟩
    rw [integral_map mf.aemeasurable (by fun_prop),integral_map mf.aemeasurable (by fun_prop)]
    have rep (k : ℕ) : exp (-((n:ℝ)*f k)) = exp (-(n:ℝ))^k := by
      rw [←exp_nat_mul]; congr 1; dsimp [f]; ring
    simp_rw [rep]
    exact h _ hz
  apply Measure.ext_of_singleton
  intro k
  have eq' := congrArg (fun P : Measure ℝ => P {f k}) eq
  have pre : f ⁻¹' {f k} = {k} := by ext i; simp [f]
  simpa only [Measure.map_apply mf (measurableSet_singleton _),pre] using eq'

end LeanQueueingTheory.Probability

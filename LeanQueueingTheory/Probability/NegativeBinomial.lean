import LeanQueueingTheory.Probability.GeometricProperties
import Mathlib.Probability.HasLaw
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Sym.Card

/-! # The negative binomial law (definition 2.12)
A product of geometric waiting blocks realizes the failure count before the
k-th success. Adding k counts all trials, including the successes. -/
namespace LeanQueueingTheory.Probability.NegativeBinomial
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable (p : Geometric.Parameters) (k : ℕ)

/-- Independent blocks of failures, one block per success. -/
noncomputable def blocks := Measure.pi (fun _ : Fin k => Geometric.failures p)
instance : IsProbabilityMeasure (blocks p k) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin k => Geometric.failures p)))

noncomputable def failures : Measure ℕ := (blocks p k).map (fun f => ∑ i, f i)
noncomputable def trials : Measure ℕ := (failures p k).map (fun n => n + k)

instance : IsProbabilityMeasure (failures p k) := Measure.isProbabilityMeasure_map (by fun_prop)
instance : IsProbabilityMeasure (trials p k) := Measure.isProbabilityMeasure_map (by fun_prop)

theorem hasLaw_failures_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Fin k → Ω → ℕ) (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (Geometric.failures p) P) :
    HasLaw (fun ω => ∑ i, X i ω) (failures p k) P := by
  have h : HasLaw (fun f : Fin k → ℕ => ∑ i, f i) (failures p k) (blocks p k) :=
    ⟨by fun_prop, rfl⟩
  exact h.fun_comp (hind.hasLaw_pi hX)

/-- Stars and bars counts the tuples with a specified total. -/
theorem failures_mass (n : ℕ) : (failures p k).real {n} =
    ((k + n - 1).choose n : ℝ) * (1 - p.failure)^k * p.failure^n := by
  classical
  let s := (Finset.univ : Finset (Fin k)).piAntidiag n
  have he : (fun f : Fin k → ℕ => ∑ i, f i) ⁻¹' {n} = (s : Set (Fin k → ℕ)) := by
    ext f
    simp [s]
  have hcard : s.card = (k + n - 1).choose n := by
    simp only [s, ← Finset.map_sym_eq_piAntidiag, Finset.card_map, Finset.sym_univ,
      Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [failures, map_measureReal_apply (by fun_prop) (measurableSet_singleton _), he,
    ← sum_measureReal_singleton]
  have hprod (f : Fin k → ℕ) (hf : f ∈ s) :
      (blocks p k).real {f} = (1 - p.failure)^k * p.failure^n := by
    have hsum : ∑ i, f i = n := (Finset.mem_piAntidiag.mp hf).1
    rw [measureReal_def, blocks, Measure.pi_singleton, ENNReal.toReal_prod]
    change (∏ i, (Geometric.failures p).real {f i}) = _
    simp only [Geometric.failures_mass, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, hsum]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, nsmul_eq_mul, hcard]
  ring

theorem trials_mass_shift (n : ℕ) : (trials p k).real {n + k} = (failures p k).real {n} := by
  rw [trials, map_measureReal_apply (by fun_prop) (measurableSet_singleton _)]
  congr 1
  ext x
  simp

theorem trials_mass_of_lt {r : ℕ} (hr : r < k) : (trials p k).real {r} = 0 := by
  rw [trials, map_measureReal_apply (by fun_prop) (measurableSet_singleton _)]
  have he : (fun n : ℕ => n + k) ⁻¹' {r} = ∅ := by
    ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    omega
  rw [he, measureReal_empty]

private theorem block_memLp (i : Fin k) : MemLp (fun f : Fin k → ℕ => (f i : ℝ)) 2 (blocks p k) := by
  have h := (memLp_two_iff_integrable_sq (measurable_of_countable (fun n : ℕ => (n : ℝ))).aestronglyMeasurable).mpr
    (Geometric.integrable_failures_sq p)
  exact h.comp_measurePreserving (measurePreserving_eval (fun _ : Fin k => Geometric.failures p) i)

theorem mean_failures : ∫ n : ℕ, (n : ℝ) ∂failures p k = k * (p.failure / (1 - p.failure)) := by
  rw [failures, integral_map (by fun_prop) (by fun_prop)]
  simp only [Nat.cast_sum]
  rw [integral_finsetSum _ (fun i _ => (block_memLp p k i).integrable (by norm_num))]
  have h (i : Fin k) : (∫ f : Fin k → ℕ, (f i : ℝ) ∂blocks p k) = p.failure / (1 - p.failure) := by
    exact ((measurePreserving_eval (fun _ : Fin k => Geometric.failures p) i).hasLaw.integral_comp
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).aestronglyMeasurable).trans
      (Geometric.mean_failures p)
  simp [h, nsmul_eq_mul]

theorem variance_failures : variance (fun n : ℕ => (n : ℝ)) (failures p k) =
    k * (p.failure / (1 - p.failure)^2) := by
  rw [failures, variance_map (by fun_prop) (by fun_prop)]
  have h := variance_sum_pi (μ := fun _ : Fin k => Geometric.failures p)
    (X := fun _ n => (n : ℝ)) (fun _ => (memLp_two_iff_integrable_sq
      (measurable_of_countable _).aestronglyMeasurable).mpr (Geometric.integrable_failures_sq p))
  rw [show (∑ i, fun ω : Fin k → ℕ => (ω i : ℝ)) =
      (fun ω => ∑ i, (ω i : ℝ)) by ext ω; simp] at h
  simpa [Function.comp_def, blocks, Geometric.variance_failures, nsmul_eq_mul] using h

theorem mean_trials : ∫ n : ℕ, (n : ℝ) ∂trials p k = k / (1 - p.failure) := by
  have hi : Integrable (fun n : ℕ => (n : ℝ)) (failures p k) := by
    rw [failures, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def] using integrable_finsetSum Finset.univ
      (fun i _ => (block_memLp p k i).integrable (by norm_num))
  rw [trials, integral_map (by fun_prop) (by fun_prop)]
  simp only [Nat.cast_add]
  rw [integral_add hi (integrable_const _), mean_failures]
  simp only [integral_const, probReal_univ, one_smul]
  field_simp [(sub_pos.mpr p.failure_lt_one).ne']
  ring

theorem variance_trials : variance (fun n : ℕ => (n : ℝ)) (trials p k) =
    k * (p.failure / (1 - p.failure)^2) := by
  rw [trials, variance_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, Nat.cast_add]
  rw [variance_add_const (measurable_of_countable _).aestronglyMeasurable, variance_failures]

end LeanQueueingTheory.Probability.NegativeBinomial

import LeanQueueingTheory.Markov.GeometricDrift

/-! # Computing stationary probabilities by occupation averages from a single state -/
namespace LeanQueueingTheory.Markov.StationaryLimit
open ProbabilityTheory MeasureTheory Filter Set
open scoped Topology ENNReal
variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]

theorem occupation_limit (K : Kernel E E) [IsMarkovKernel K] (π : Measure E) [IsProbabilityMeasure π]
    (inv : K.Invariant π) (unique : ∀ ν : Measure E, IsProbabilityMeasure ν → K.Invariant ν → ν=π)
    (o : E) (ho : 0 < π {o}) (j : E) :
    Tendsto (fun n => average (fun k i => ((K^k) o).real {i}) n j) atTop (𝓝 (π.real {j})) := by
  have mark (n : ℕ) : IsMarkovKernel (K^n) := Uniformization.pow_markov K n
  have powers (n : ℕ) : (K^n).Invariant π := by
    induction n with
    | zero => change Kernel.id ∘ₘ π=π; simp
    | succ n ih => exact ih.comp inv
  let p (n : ℕ) (i : E) := ((K^n) o).real {i}
  have hpos : 0<π.real {o} := ENNReal.toReal_pos ho.ne' (measure_ne_top _ _)
  have bound (n : ℕ) (i : E) : p n i ≤ π.real {i}/π.real {o} := by
    apply (le_div_iff₀ hpos).mpr; rw [mul_comm]
    have sum := composition_atoms (K^n) π i
    have eq : (K^n) ∘ₘ π=π := powers n
    rw [eq] at sum
    exact (sum.summable.le_tsum o (fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg)).trans_eq sum.tsum_eq
  have step (n : ℕ) (i : E) : HasSum (fun j => p n j*(K j).real {i}) (p (n+1) i) := by
    change HasSum _ (((K^(n+1)) o).real {i}); rw [pow_succ']; exact composition_atoms K ((K^n) o) i
  apply tendsto_of_subseq_tendsto; intro u hu
  obtain ⟨w,hw,hm,hK,σ,_,lim⟩ := dominated_subsequence p (fun i j => (K i).real {j})
    (fun _ _ => measureReal_nonneg) (fun n => atom_total ((K^n) o))
    (fun _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩) step _ ((atom_total π).summable.div_const _) bound u hu
  obtain ⟨ν,hν,stationary,atoms⟩ := measure_of_balance K w (fun i => (hw i).1) hm hK
  rw [unique ν hν stationary] at atoms
  exact ⟨σ,atoms j ▸ lim j⟩

end LeanQueueingTheory.Markov.StationaryLimit

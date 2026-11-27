import LeanQueueingTheory.Queue.RenewalBoundary

/-! # The finite boundary equations determine a GI/M/s equilibrium on all levels -/
namespace LeanQueueingTheory.Queue.RenewalServers
open MeasureTheory ProbabilityTheory Set Matrix Markov
open scoped ENNReal NNReal
variable {z : ℝ} (hz : z∈Ioo 0 1) (b : ℕ) (P : Measure ℕ) [IsProbabilityMeasure P]

noncomputable def boundary :=
  ((atArrival (b+1) (Nat.succ_pos _) P) ∘ₖ expand hz b).map (clip b)
instance : IsMarkovKernel (boundary hz b P) := by
  unfold boundary; exact Kernel.IsMarkovKernel.map _ Measurable.of_discrete

theorem boundary_solution : ∃ ν : Measure (Fin (b+1)),IsProbabilityMeasure ν ∧ (boundary hz b P).Invariant ν := by
  let K:=boundary hz b P
  let M : Matrix (Fin (b+1)) (Fin (b+1)) ℝ := fun i j => (K i).real {j}
  obtain ⟨a,nn,total,inv⟩ := FiniteInvariant.stationary_row M (fun _ _ => measureReal_nonneg) (fun i => FiniteInvariant.real_sum_one (K i))
  let q := PMF.ofFintype (fun j => ENNReal.ofReal (a j)) (by rw [←ENNReal.ofReal_sum_of_nonneg (fun j _ => nn j),total,ENNReal.ofReal_one])
  have atom (j) : q.toMeasure.real {j}=a j := by
    rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
    exact ENNReal.toReal_ofReal (nn j)
  refine ⟨q.toMeasure,inferInstance,(FiniteInvariant.balance_iff K q.toMeasure).mpr ?_⟩
  intro j; simp only [atom]; exact congrFun inv j

variable (ν : Measure (Fin (b+1))) [IsProbabilityMeasure ν] (inv : (boundary hz b P).Invariant ν)
noncomputable def fullLaw := expand hz b ∘ₘ ν

omit [IsProbabilityMeasure ν] in
theorem projected : (fullLaw hz b ν).map (clip b)=ν := by rw [fullLaw,Measure.map_comp _ _ Measurable.of_discrete,clip_expand]; simp

include inv in
omit [IsProbabilityMeasure ν] [IsProbabilityMeasure P] in
theorem next_projected : ((atArrival (b+1) (Nat.succ_pos _) P ∘ₘ fullLaw hz b ν).map (clip b))=ν := by
  rw [fullLaw,Measure.comp_assoc,Measure.map_comp _ _ Measurable.of_discrete]; exact inv

omit [IsProbabilityMeasure ν] in
theorem geometric_mass (m : ℕ) :
    fullLaw hz b ν {b+m}=ν {Fin.last b}*(ENNReal.ofReal (1-z)*(ENNReal.ofReal z)^m) := by
  rw [fullLaw,Measure.bind_apply (measurableSet_singleton _) (expand hz b).aemeasurable,lintegral_fintype]
  simp only [high_expand,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,excess_mass,mul_comm (ν _)]

include inv
/-- The low rows are solved on 0,...,s-1 with all larger states folded into
s-1. Replacing that top state by its geometric excess recovers an invariant
probability for the original, uncensored arrival chain. -/
theorem arrival_invariant (root : RenewalRoot.pgf P z=z) :
    (atArrival (b+1) (Nat.succ_pos _) P).Invariant (fullLaw hz b ν) := by
  let π:=fullLaw hz b ν
  let Q:=atArrival (b+1) (Nat.succ_pos _) P ∘ₘ π
  have probπ : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (expand hz b ∘ₘ ν))
  have aggregate : Q.map (clip b)=π.map (clip b) := (next_projected hz b P ν inv).trans (projected hz b ν).symm
  have upper (m : ℕ) : Q {b+(m+1)}=π {b+(m+1)} := by
    change (atArrival _ _ P ∘ₘ (expand hz b ∘ₘ ν)) _=(expand hz b ∘ₘ ν) _
    rw [Measure.comp_assoc,Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _),
      Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _),lintegral_fintype,lintegral_fintype]
    simp only [high_after hz P root]
  have other (j : ℕ) (ne : j≠b) : Q {j}=π {j} := by
    rcases lt_or_gt_of_ne ne with h|h
    · let l : Fin (b+1) := ⟨j,by omega⟩
      have seteq : clip b ⁻¹' {l}={j} := by
        ext n; change clip b n=l ↔ n=j; rw [Fin.ext_iff]; change min b n=j ↔ _; omega
      have eq:=congrArg (fun u : Measure (Fin (b+1)) => u {l}) aggregate
      simpa only [Measure.map_apply Measurable.of_discrete (measurableSet_singleton l),seteq] using eq
    · obtain ⟨m,hm⟩ : ∃ m,b+(m+1)=j := ⟨j-b-1,by omega⟩
      rw [←hm]; exact upper _
  apply Measure.ext_of_singleton; intro j
  change Q {j}=π {j}
  by_cases h : j=b
  · subst j
    have comp : Q {b}ᶜ=π {b}ᶜ := by
      rw [←lintegral_indicator_one (measurableSet_singleton b).compl,←lintegral_indicator_one (μ := π) (measurableSet_singleton b).compl,
        lintegral_countable',lintegral_countable']
      apply tsum_congr; intro n; by_cases hn : n=b <;> simp [hn,Set.indicator,other]
    have prQ : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (atArrival _ _ P ∘ₘ π))
    have h1:=measure_add_measure_compl (μ := Q) (measurableSet_singleton b)
    have h2:=measure_add_measure_compl (μ := π) (measurableSet_singleton b)
    rw [measure_univ,comp] at h1; rw [measure_univ] at h2
    exact (ENNReal.add_left_inj (measure_ne_top π _)).mp (h1.trans h2.symm)
  · exact other _ h

end LeanQueueingTheory.Queue.RenewalServers

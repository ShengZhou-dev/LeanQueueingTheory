import LeanQueueingTheory.Queue.RenewalEquilibrium

/-! # The stable GI/M/s arrival distribution and its geometric upper levels -/
namespace LeanQueueingTheory.Queue.RenewalServers
open MeasureTheory ProbabilityTheory Set Probability.Randomization Markov
open scoped ENNReal NNReal

theorem all_counts (A : Measure ℝ≥0) [IsProbabilityMeasure A] (g : ℝ≥0)
    (hm : Integrable (fun s : ℝ≥0 => (s:ℝ)) A) (stable : 1<(g:ℝ)*∫ s : ℝ≥0,(s:ℝ) ∂A) (m : ℕ) :
    0<(arrivals g ∘ₘ A) {m} := by
  have gpos : 0<(g:ℝ) := by by_contra! h; have hg := le_antisymm h g.coe_nonneg; simp [hg] at stable; norm_num at stable
  have pos : 0<∫ s : ℝ≥0,(s:ℝ) ∂A := pos_of_mul_pos_right (zero_lt_one.trans stable) g.coe_nonneg
  have support := (integral_pos_iff_support_of_nonneg (fun s : ℝ≥0 => s.coe_nonneg) hm).mp pos
  rw [mixed_mass,lintegral_pos_iff_support (by fun_prop)]
  apply support.trans_le (measure_mono ?_)
  intro s h
  have hs : 0<(s:ℝ) := lt_of_le_of_ne s.coe_nonneg (Ne.symm h)
  change ENNReal.ofReal _≠0
  apply (ENNReal.ofReal_pos.mpr ?_).ne'
  simp only [NNReal.coe_mul]; positivity

/-- The finite boundary problem is stochastic even at roots where explicit
rational formulas for the low probabilities have vanishing denominators. -/
theorem stable_law (b : ℕ) (A : Measure ℝ≥0) [IsProbabilityMeasure A] (μ : ℝ≥0)
    (hm : Integrable (fun s : ℝ≥0 => (s:ℝ)) A)
    (stable : 1<(((b+1:ℕ):ℝ≥0)*μ:ℝ≥0)*(∫ s : ℝ≥0,(s:ℝ) ∂A)) :
    let g : ℝ≥0 := (b+1:ℕ)*μ
    let P:=arrivals g ∘ₘ A
    let K:=atArrival (b+1) (Nat.succ_pos b) P
    ∃ (z : ℝ) (hz : z∈Ioo 0 1) (q : Measure (Fin (b+1))),
      IsProbabilityMeasure q ∧ (boundary hz b P).Invariant q ∧
      (∫ s : ℝ≥0,Real.exp (-(g:ℝ)*(1-z)*s) ∂A)=z ∧
      K.Invariant (fullLaw hz b q) ∧
      (∀ π : Measure ℕ,IsProbabilityMeasure π → K.Invariant π → π=fullLaw hz b q) ∧
      ∀ m : ℕ,(fullLaw hz b q).real {b+m}=(fullLaw hz b q).real {b}*z^m := by
  intro g P K
  have mean:=integrable_service_count A g hm
  have super : 1<∫ n : ℕ,(n:ℝ) ∂P := (service_count_mean A g hm) ▸ stable
  obtain ⟨z,⟨hz,root⟩,_⟩:=RenewalRoot.unique_root P mean super (FiniteMG1.zero_arrivals_pos g A)
  obtain ⟨q,hq,inv⟩:=boundary_solution hz b P
  let := hq
  let π:=fullLaw hz b q
  have hπ : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (expand hz b ∘ₘ q))
  have stat := arrival_invariant hz b P q inv root
  refine ⟨z,hz,q,hq,inv,(service_pgf A g ⟨hz.1.le,hz.2.le⟩).symm.trans root,stat,
    fun ν _ hν => unique _ _ P (all_counts A g hm stable) ν π hν stat,?_⟩
  intro m
  have e0:=geometric_mass hz b q 0
  simp only [Nat.add_zero,pow_zero,mul_one] at e0
  simp only [measureReal_def,geometric_mass hz b q m,e0,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hz.1.le,mul_assoc]

end LeanQueueingTheory.Queue.RenewalServers

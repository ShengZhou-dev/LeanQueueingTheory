import LeanQueueingTheory.Markov.LevelNecessity

/-! # A common reachable background phase suffices for the Poisson equation -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath
open Matrix
variable {I : Type*} [Fintype I] [Nonempty I] (P : Matrix I I ℝ)
  (nn : ∀ i j,0≤P i j) (row : ∀ i,∑ j,P i j=1) (o : I)
  (to_o : ∀ i,Relation.ReflTransGen (fun i j => 0<P i j) i o)
include nn row to_o

theorem harmonic_attractor (u : I → ℝ) (h : P *ᵥ u=u) : ∃ c,∀ i,u i=c := by
  have upper (v : I → ℝ) (hv : P *ᵥ v=v) (j : I) : v j≤v o := by
    obtain ⟨a,_,ha⟩:=Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    have le (i : I) : v i≤v a:=ha i (Finset.mem_univ _)
    have edge {i k : I} (hi : v i=v a) (pos : 0<P i k) : v k=v a := by
      have eq : ∑ l,P i l*(v a-v l)=0 := by
        simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,row,one_mul]
        exact sub_eq_zero.mpr (hi.symm.trans (congrFun hv i).symm)
      have e:=(Finset.sum_eq_zero_iff_of_nonneg (fun l _ => mul_nonneg (nn i l) (sub_nonneg.mpr (le l)))).mp eq k (Finset.mem_univ _)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left pos.ne')).symm
    have path {k : I} (p : Relation.ReflTransGen (fun i j => 0<P i j) a k) : v k=v a := by
      induction p with | refl => rfl | tail _ step ih => exact edge ih step
    rw [path (to_o a)]; exact le j
  have neg : P *ᵥ (-u)= -u := by rw [mulVec_neg,h]
  exact ⟨u o,fun i => le_antisymm (upper u h i) (neg_le_neg_iff.mp (upper (-u) neg i))⟩

section
variable {J L : Type*} [Fintype J] [Fintype L] [DecidableEq I]
  [MeasurableSpace (StripState J I)] [MeasurableSingletonClass (StripState J I)] (Q : Strip J I L)
open MeasureTheory ProbabilityTheory
omit nn row to_o in
theorem Strip.stationary_of_attractor (a : I)
    (to_a : ∀ i,Relation.ReflTransGen (fun i j => 0<Q.background i j) i a)
    (π : I → ℝ) (unit : ∑ i,π i=1) (stat : π ᵥ* Q.background=π) (reach : Q.events.Communicates) :
    (∃ μ : Measure (StripState J I),IsProbabilityMeasure μ ∧
      ∀ t,(Uniformization.transition Q.events.kernel Q.events.speed t).Invariant μ) ↔ π ⬝ᵥ Q.drift<0 := by
  obtain ⟨g,eg⟩:=Q.corrected_of_harmonic π unit stat
    (harmonic_attractor Q.background Q.background_nonneg Q.background_rows a to_a)
  constructor
  · rintro ⟨μ,hμ,inv⟩; let :=hμ
    exact Q.necessary_of_corrector g eg reach μ ((Uniformization.invariant_iff _ Q.events.positive μ).mp inv)
  · exact Q.stable_of_corrector g eg
end

end LeanQueueingTheory.Markov.QuasiBirthDeath

import LeanQueueingTheory.Markov.StationaryIncrements

/-! # A nonnegative subharmonic test in a communicating stationary class -/
namespace LeanQueueingTheory.Markov.BoundedEvents
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
variable {E L : Type*} [Fintype L] [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  (J : BoundedEvents E L)

def Reaches (x y : E) : Prop := Relation.ReflTransGen (fun i j => ∃ l,0<J.rate i l ∧ J.move i l=j) x y

def Communicates : Prop := ∀ x y, J.Reaches x y

theorem positive_atom_of_reach (π : Measure E) [IsProbabilityMeasure π]
    (inv : J.kernel.Invariant π) (i : E) (reach : ∀ x,J.Reaches x i) : 0<π {i} := by
  obtain ⟨x,hx⟩ : ∃ x,0<π {x} := by
    by_contra! h
    have z : π univ=0 := (measure_null_iff_singleton (Set.to_countable _)).mpr (fun j _ => nonpos_iff_eq_zero.mp (h j))
    simp at z
  have stat : (Uniformization.transition J.kernel J.speed 1).Invariant π := Uniformization.invariant _ inv _
  apply invariant_positive _ π stat hx
  have path:=reach x
  clear reach
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨l,hl,rfl⟩:=edge
    exact ih.tail (J.positive_move _ l hl)

theorem positive_atoms (reach : J.Communicates) (π : Measure E) [IsProbabilityMeasure π]
    (inv : J.kernel.Invariant π) (i : E) : 0<π {i} := J.positive_atom_of_reach π inv i (fun x => reach x i)

/-- Finite first moments of the test itself are unnecessary. The bounded
increments justify truncation. A zero propagates along positive-rate edges. -/
theorem subharmonic_zero_on_path (π : Measure E) [IsProbabilityMeasure π] (inv : J.kernel.Invariant π)
    (f : E → ℝ) (nn : ∀ x,0≤f x) (o : E) (start : f o=0)
    {c : ℝ} (hc : 0≤c) (bound : ∀ i l,|f (J.move i l)-f i|≤c)
    (gen : ∀ i,0≤J.generator f i) (pos₀ : 0<π {o}) (j : E) (path : J.Reaches o j) : f j=0 := by
  have int : Integrable (J.generator f) π := Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    ((J.speed:ℝ)*c) (ae_of_all _ (fun i => by simpa only [Real.norm_eq_abs] using J.generator_bound f hc bound i))
  have eq:= (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ gen) int).mp (J.invariant_increment π inv f nn hc bound)
  have both : 0<π {j} ∧ f j=0 := by
    induction path with
    | refl => exact ⟨pos₀,start⟩
    | @tail i j _ edge ih =>
      obtain ⟨l,pos,rfl⟩:=edge
      refine ⟨invariant_positive J.kernel π inv ih.1 (.single (J.positive_step i l pos)),?_⟩
      have v:=ae_iff_of_countable.mp eq i ih.1.ne'
      simp only [generator,ih.2,sub_zero] at v
      have term:=(Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (J.rate i k).coe_nonneg (nn _))).mp v l (Finset.mem_univ _)
      exact (mul_eq_zero.mp term).resolve_left (NNReal.coe_pos.mpr pos).ne'
  exact both.2

theorem subharmonic_zero (π : Measure E) [IsProbabilityMeasure π] (inv : J.kernel.Invariant π)
    (reach : J.Communicates) (f : E → ℝ) (nn : ∀ x,0≤f x) (o : E) (start : f o=0)
    {c : ℝ} (hc : 0≤c) (bound : ∀ i l,|f (J.move i l)-f i|≤c)
    (gen : ∀ i,0≤J.generator f i) (j : E) : f j=0 :=
  J.subharmonic_zero_on_path π inv f nn o start hc bound gen (J.positive_atoms reach π inv o) j (reach o j)


end LeanQueueingTheory.Markov.BoundedEvents

import LeanQueueingTheory.Probability.IidSequence
import Mathlib.MeasureTheory.Measure.Prod

/-! # Successive observations at regeneration times

If the first observation and the restarted sample have joint law equal to
the product of the observation law and the original sample law, all successive
observations on that same sample have the infinite iid product law.
-/
namespace LeanQueueingTheory.Probability.RegenerativeSequence
open MeasureTheory ProbabilityTheory Set
open IidSequence
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

def observations (first : Ω → E) (restart : Ω → Ω) (w : Ω) (n : ℕ) := first (restart^[n] w)

private def cylinder {S : Type*} (X : S → ℕ → E) (A : ℕ → Set E) (n : ℕ) :=
  {w | ∀ i < n, X w i ∈ A i}

private theorem measurable_cylinder {S : Type*} [MeasurableSpace S] {X : S → ℕ → E}
    (hX : ∀ i, Measurable (fun w => X w i)) {A : ℕ → Set E} (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    MeasurableSet (cylinder X A n) := by
  unfold cylinder
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => hX i (hA i)))

omit [MeasurableSpace E] in
private theorem cylinder_succ {S : Type*} (X : S → ℕ → E) (R : S → S)
    (h : ∀ w i, X w (i+1) = X (R w) i) (A : ℕ → Set E) (n : ℕ) :
    cylinder X A (n+1) = (fun w => (X w 0, R w)) ⁻¹' (A 0 ×ˢ cylinder X (fun i => A (i+1)) n) := by
  ext w
  change (∀ i < n+1, X w i ∈ A i) ↔ X w 0 ∈ A 0 ∧ ∀ i < n, X (R w) i ∈ A (i+1)
  constructor
  · intro hw
    exact ⟨hw 0 (Nat.zero_lt_succ n), fun i hi => h w i ▸ hw (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨h0,ht⟩ (_ | i) hi
    · exact h0
    · rw [h]
      exact ht i (Nat.lt_of_succ_lt_succ hi)

omit [MeasurableSpace E] in
private theorem padded_cylinder {S : Type*} (s : Finset ℕ) (t : ℕ → Set E) (f : S → ℕ → E) :
    f ⁻¹' (s : Set ℕ).pi t = cylinder f (fun i => if i ∈ s then t i else univ) (s.sup id+1) := by
  ext w
  change (∀ i ∈ s, f w i ∈ t i) ↔ ∀ i < s.sup id+1, f w i ∈ _
  constructor
  · intro hw i _
    by_cases hi : i ∈ s <;> simp [hi, hw]
  · intro hw i hi
    have hlt : i < s.sup id+1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    simpa [hi] using hw i hlt

theorem iid_law (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    (first : Ω → E) (restart : Ω → Ω) (hf : Measurable first) (hr : Measurable restart)
    (h : HasLaw (fun w => (first w, restart w)) (μ.prod P) P) :
    HasLaw (observations first restart) (Measure.infinitePi (fun _ : ℕ => μ)) P := by
  let X := observations first restart
  let Q := Measure.infinitePi (fun _ : ℕ => μ)
  have hx (i : ℕ) : Measurable (fun w => X w i) := hf.comp (hr.iterate i)
  have hm : Measurable X := measurable_pi_iff.mpr hx
  have shift (w : Ω) (i : ℕ) : X w (i+1) = X (restart w) i := by
    simp only [X, observations, Function.iterate_succ_apply]
  have shift' (w : ℕ → E) (i : ℕ) : w (i+1) = suffix 1 w i := by simp [suffix, Nat.add_comm]
  have cyl (n : ℕ) (A : ℕ → Set E) (hA : ∀ i, MeasurableSet (A i)) :
      P (cylinder X A n) = Q (cylinder id A n) := by
    induction n generalizing A with
    | zero => simp [cylinder, Q]
    | succ n ih =>
      let T := fun i => A (i+1)
      have ht (i) : MeasurableSet (T i) := hA (i+1)
      have h1 := measurable_cylinder hx ht n
      have h2 := measurable_cylinder (X := @id (ℕ → E)) (fun i => measurable_pi_apply i) ht n
      rw [cylinder_succ X restart shift, cylinder_succ id (suffix 1) shift']
      change P ((fun w => (first w, restart w)) ⁻¹' (A 0 ×ˢ cylinder X T n)) =
        Q ((fun w => (w 0, suffix 1 w)) ⁻¹' (A 0 ×ˢ cylinder id T n))
      calc
        _ = (μ.prod P) (A 0 ×ˢ cylinder X T n) := h.measure_eq ((hA 0).prod h1)
        _ = (μ.prod Q) (A 0 ×ˢ cylinder id T n) := by rw [Measure.prod_prod, Measure.prod_prod, ih T ht]
        _ = _ := ((head_tail_law μ).measure_eq (p := fun z => z ∈ A 0 ×ˢ cylinder id T n) ((hA 0).prod h2)).symm
  refine ⟨hm.aemeasurable, Measure.eq_infinitePi _ (fun s t ht => ?_)⟩
  classical
  let n := s.sup id + 1
  let A := fun i => if i ∈ s then t i else univ
  have hA i : MeasurableSet (A i) := by by_cases hi : i ∈ s <;> simp [A, hi, ht]
  change P.map X ((s : Set ℕ).pi t) = _
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet (fun i _ => ht i)), padded_cylinder]
  change P (cylinder X A n) = _
  rw [cyl n A hA]
  change Q (cylinder id (fun i => if i ∈ s then t i else univ) (s.sup id+1)) = _
  rw [← padded_cylinder]
  exact Measure.infinitePi_pi _ (fun i _ => ht i)

end LeanQueueingTheory.Probability.RegenerativeSequence

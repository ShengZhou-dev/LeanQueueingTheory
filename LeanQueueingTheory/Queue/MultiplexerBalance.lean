import LeanQueueingTheory.Queue.MultiplexerPhases

/-! # Exact stationary probabilities for the finite multiplexer -/
namespace LeanQueueingTheory.Queue.StatisticalMultiplexer.Parameters
open MeasureTheory ProbabilityTheory Markov
open scoped NNReal ENNReal
variable {K n : ℕ} (P : Parameters)
variable (ar : ∀ i,0<P.arrival i) (sw : ∀ i,0<P.switching i) (sp : 0<P.service)

private abbrev Reaches (x y : PhaseState K n) :=
  Relation.ReflTransGen (fun a b => 0<((P.process K n).kernel a).real {b}) x y

private theorem edge (x : PhaseState K n) (l : Fin 3) (h : 0<P.rates x l) : P.Reaches x (step x l) :=
  .single (ENNReal.toReal_pos ((P.process K n).positive_step x l h).ne' (measure_ne_top _ _))

include sp in
private theorem drain (i : Bool) (a b : Fin (K*n+1)) (le : b≤a) : P.Reaches (i,a) (i,b) := by
  have down (k : ℕ) (bound : k<K*n+1) (hk : b.val≤k) : P.Reaches (i,⟨k,bound⟩) (i,b) := by
    induction k with
    | zero => have z : b=⟨0,bound⟩:=Fin.ext (by change b.val=0; omega); rw [z]
    | succ k ih =>
      by_cases equal : b.val=k+1
      · rw [show b=⟨k+1,bound⟩ from Fin.ext equal]
      · let x : PhaseState K n:=(i,⟨k+1,bound⟩)
        have h:=P.edge x 2 (by simpa [rates,x] using sp)
        exact h.trans (ih (by omega) (by omega))
  exact down a a.isLt le

include ar in
private theorem fill (i : Bool) (m : ℕ) (hm : m≤K) :
    P.Reaches (K := K) (n := n) (i,0) (i,⟨m*n,Nat.lt_succ_of_le (Nat.mul_le_mul_right n hm)⟩) := by
  induction m with
  | zero => simp only [Nat.zero_mul]; exact .refl
  | succ m ih =>
    let x : PhaseState K n:=(i,⟨m*n,by have:=Nat.mul_le_mul_right n (show m≤K by omega); omega⟩)
    have room : admits x := by
      change m*n+n≤K*n
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right n hm
    have h:=P.edge x 1 (by simpa [rates,x] using ar i)
    have e : step x 1=(i,⟨(m+1)*n,by have:=Nat.mul_le_mul_right n hm; omega⟩) := by
      simp [step,offered,room,x,Nat.succ_mul]
    exact (ih (by omega)).trans (e ▸ h)

include ar sw sp in
theorem communicates (x y : PhaseState K n) : P.Reaches x y := by
  obtain ⟨i,a⟩:=x; obtain ⟨j,b⟩:=y
  have toEmpty:=P.drain sp i a (⟨0,by omega⟩:Fin (K*n+1)) (Nat.zero_le _)
  let empty (k : Bool) : PhaseState K n:=(k,0)
  have flip : P.Reaches (empty i) (empty j) := by
    by_cases same : i=j
    · subst j; rfl
    · have eq : (!i)=j := by cases i <;> cases j <;> simp_all
      have edge:=P.edge (empty i) 0 (by simpa [rates,empty] using sw i)
      simpa [step,empty,eq] using edge
  have full:=P.fill (n := n) ar j K (le_refl _)
  exact toEmpty.trans (flip.trans (full.trans (P.drain sp j _ b (by change b.val≤K*n; omega))))

include ar sw sp in
theorem solve (K n : ℕ) : ∃ π : Measure (PhaseState K n),IsProbabilityMeasure π ∧
    (∀ t,(Uniformization.transition (P.process K n).kernel P.speed t).Invariant π) ∧
    ∀ x,π.real {x}=FiniteInvariant.solution (fun i j => ((P.process K n).kernel i).real {j}) x :=
  FiniteInvariant.exact_stationary _ P.speed (P.communicates ar sw sp)

end LeanQueueingTheory.Queue.StatisticalMultiplexer.Parameters

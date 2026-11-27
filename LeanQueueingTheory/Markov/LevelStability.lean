import LeanQueueingTheory.Markov.LevelProcess

/-! # Negative phase-average drift produces a stationary QBD law -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.Strip
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
variable {J I L : Type*} [Fintype J] [Fintype I] [Nonempty I] [DecidableEq I] [Fintype L]
variable [MeasurableSpace (StripState J I)] [MeasurableSingletonClass (StripState J I)]
variable (Q : Strip J I L)

noncomputable def bottom (J I : Type*) [Fintype J] [Fintype I] : Finset (StripState J I) := by
  classical
  exact Finset.univ.image Sum.inl ∪ Finset.univ.image (fun i => Sum.inr (0,i))

omit [Nonempty I] [DecidableEq I] [MeasurableSpace (StripState J I)] [MeasurableSingletonClass (StripState J I)] in
theorem tail_cases (x : StripState J I) (outside : x∉bottom J I) : ∃ n i,x=.inr (n+1,i) := by
  classical
  cases x with
  | inl j => simp [bottom] at outside
  | inr x =>
    obtain ⟨n,i⟩:=x
    cases n with
    | zero => simp [bottom] at outside
    | succ n => exact ⟨n,i,rfl⟩

noncomputable def weight (g : I → ℝ) (θ : ℝ) (x : StripState J I) : ℝ≥0 :=
  ⟨Real.exp (θ*height g x),(Real.exp_pos _).le⟩

omit [Nonempty I] [DecidableEq I] [MeasurableSpace (StripState J I)] [MeasurableSingletonClass (StripState J I)] in
theorem summable_weight (g : I → ℝ) {θ : ℝ} (pos : 0<θ) :
    Summable (fun x : StripState J I => ((weight g θ x:ℝ)⁻¹)) := by
  apply Summable.sum _ (hasSum_fintype _).summable
  change Summable (fun p : ℕ × I => (Real.exp (θ*((p.1:ℝ)+g p.2)))⁻¹)
  apply (summable_prod_of_nonneg (fun _ => (inv_pos.mpr (Real.exp_pos _)).le)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  have s:=summable_geometric_of_lt_one (Real.exp_pos (-θ)).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos pos))
  apply (s.mul_right (∑ i,Real.exp (-(θ*g i)))).congr
  intro n
  simp only [tsum_fintype,Finset.mul_sum,←Real.exp_nat_mul,←Real.exp_neg,←Real.exp_add]
  exact Finset.sum_congr rfl fun i _ => congrArg Real.exp (by ring)

omit [DecidableEq I] in
theorem exponential_stationary {δ : ℝ} (g : I → ℝ) (eg : ∀ i,(∑ l,(Q.mark i l:ℝ)*Q.shift g i l)=δ)
    (neg : δ<0) :
    ∃ (μ : Measure (StripState J I)) (θ : ℝ) (M : ℝ≥0),0<θ ∧ IsProbabilityMeasure μ ∧
      Q.events.kernel.Invariant μ ∧ ∀ x,μ.real {x}≤(M:ℝ)/(weight g θ x:ℝ) := by
  classical
  obtain ⟨θ,ε,hθ,hε,tilt⟩:=common_tilt (fun i l => (Q.mark i l:ℝ)) (Q.shift g) (fun i => eg i ▸ neg)
  let V:=weight (J := J) g θ
  have out (x : StripState J I) (bad : x∉bottom J I) :
      Q.events.generator (fun j => (V j:ℝ)) x≤ -(Q.events.speed*ε)*(V x:ℝ) := by
    obtain ⟨n,i,rfl⟩:=tail_cases x bad
    let x : StripState J I:=.inr (n+1,i)
    have ratio (l : L) : (V (Q.events.move x l):ℝ)=(V x:ℝ)*Real.exp (θ*Q.shift g i l) := by
      change Real.exp _=Real.exp _*Real.exp _
      rw [←Real.exp_add,←mul_add]
      exact congrArg (fun u => Real.exp (θ*u)) (by linarith [Q.height_step g n i l])
    change (∑ l,(Q.events.rate x l:ℝ)*((V (Q.events.move x l):ℝ)-(V x:ℝ)))≤_
    have fact (l : L) : (Q.events.rate x l:ℝ)*((V (Q.events.move x l):ℝ)-(V x:ℝ))=
        ((Q.events.speed:ℝ)*(V x:ℝ))*((Q.mark i l:ℝ)*(Real.exp (θ*Q.shift g i l)-1)) := by
      rw [ratio,Q.rate,NNReal.coe_mul]; ring
    simp_rw [fact,←Finset.mul_sum]
    have z:=mul_le_mul_of_nonneg_left (tilt i) (mul_nonneg Q.events.speed.coe_nonneg (V x).coe_nonneg)
    exact z.trans_eq (by ring)
  obtain ⟨μ,M,prob,inv,_,bounds⟩:=Q.events.geometric_stationary (.inr (0,Classical.arbitrary I)) V
    (fun _ => Real.exp_pos _) (summable_weight g hθ) (bottom J I) ((Q.events.speed:ℝ)*ε)
    (mul_pos (NNReal.coe_pos.mpr Q.events.positive) hε) out
  exact ⟨μ,θ,M,hθ,prob,inv,bounds⟩

omit [DecidableEq I] in
theorem stable_of_corrector {δ : ℝ} (g : I → ℝ) (eg : ∀ i,(∑ l,(Q.mark i l:ℝ)*Q.shift g i l)=δ)
    (neg : δ<0) :
    ∃ μ : Measure (StripState J I),IsProbabilityMeasure μ ∧
      ∀ t,(Uniformization.transition Q.events.kernel Q.events.speed t).Invariant μ := by
  obtain ⟨μ,_,_,_,hμ,inv,_⟩:=Q.exponential_stationary g eg neg
  let :=hμ
  exact ⟨μ,hμ,fun t => Uniformization.invariant _ inv _⟩

theorem stable (π : I → ℝ) (unit : ∑ i,π i=1) (stat : π ᵥ* Q.background=π)
    (conn : Q.phaseConnected) (neg : π ⬝ᵥ Q.drift<0) :
    ∃ μ : Measure (StripState J I),IsProbabilityMeasure μ ∧
      ∀ t,(Uniformization.transition Q.events.kernel Q.events.speed t).Invariant μ := by
  obtain ⟨g,eg⟩:=Q.corrected π unit stat conn
  exact Q.stable_of_corrector g eg neg

end LeanQueueingTheory.Markov.QuasiBirthDeath.Strip

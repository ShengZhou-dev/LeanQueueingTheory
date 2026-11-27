import LeanQueueingTheory.Markov.LevelStability

/-! # Necessity of strict negative drift, including the critical case -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.Strip
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
variable {J I L : Type*} [Fintype J] [Fintype I] [Nonempty I] [DecidableEq I] [Fintype L]
  [MeasurableSpace (StripState J I)] [MeasurableSingletonClass (StripState J I)] (Q : Strip J I L)

omit [DecidableEq I] [Nonempty I] [MeasurableSpace (StripState J I)] [MeasurableSingletonClass (StripState J I)] in
theorem bounded_steps (g : I → ℝ) : ∃ c : ℝ,0≤c ∧ ∀ x l,
    |height g (Q.events.move x l)-height g x|≤c := by
  classical
  let edge (x : StripState J I) (l : L):=|height g (Q.events.move x l)-height g x|
  let low:=∑ x ∈ bottom J I,∑ l,edge x l
  let tail:=∑ i,∑ l,|Q.shift g i l|
  have ln : 0≤low:=Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have tn : 0≤tail:=Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨low+tail,add_nonneg ln tn,fun x l => ?_⟩
  by_cases hx : x∈bottom J I
  · have a : edge x l≤∑ k,edge x k:=Finset.single_le_sum (fun k _ => abs_nonneg _) (Finset.mem_univ l)
    have b : (∑ k,edge x k)≤low:=Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun k _ => abs_nonneg _)) hx
    exact (a.trans b).trans (le_add_of_nonneg_right tn)
  · obtain ⟨n,i,rfl⟩:=tail_cases x hx
    rw [Q.height_step]
    have a : |Q.shift g i l|≤∑ k,|Q.shift g i k|:=Finset.single_le_sum (f := fun k => |Q.shift g i k|) (fun k _ => abs_nonneg _) (Finset.mem_univ l)
    have b : (∑ k,|Q.shift g i k|)≤tail:=Finset.single_le_sum (f := fun j => ∑ k,|Q.shift g j k|) (fun j _ => Finset.sum_nonneg (fun k _ => abs_nonneg _)) (Finset.mem_univ i)
    exact (a.trans b).trans (le_add_of_nonneg_left ln)

omit [DecidableEq I] [Nonempty I] in
theorem necessary_on_ray {δ : ℝ} (g : I → ℝ) (eg : ∀ i,(∑ l,(Q.mark i l:ℝ)*Q.shift g i l)=δ)
    (i : I) (o : StripState J I) (ho : o∈bottom J I) (to_o : ∀ x,Q.events.Reaches x o)
    (ray : ∀ n,Q.events.Reaches o (.inr (n,i)))
    (μ : Measure (StripState J I)) [IsProbabilityMeasure μ] (inv : Q.events.kernel.Invariant μ) :
    δ<0 := by
  classical
  by_contra! h
  let M:=∑ x ∈ bottom J I,|height g x|
  let f (x : StripState J I):=max (height g x-M) 0
  have nn (x : StripState J I) : 0≤f x:=le_max_right ..
  obtain ⟨c,hc,bound⟩:=Q.bounded_steps g
  have steps (x : StripState J I) (l : L) : |f (Q.events.move x l)-f x|≤c := by
    apply (abs_max_sub_max_le_abs _ _ 0).trans
    simpa only [sub_sub_sub_cancel_right] using bound x l
  have low (x : StripState J I) (hx : x∈bottom J I) : f x=0 :=
    max_eq_right (sub_nonpos.mpr ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |height g i|) (fun i _ => abs_nonneg _) hx)))
  have drift (x : StripState J I) : 0≤Q.events.generator f x := by
    by_cases z : f x=0
    · apply Finset.sum_nonneg; intro l _; rw [z,sub_zero]; exact mul_nonneg (Q.events.rate x l).coe_nonneg (nn _)
    have outside : x∉bottom J I:=fun hx => z (low x hx)
    obtain ⟨n,i,rfl⟩:=tail_cases x outside
    let x : StripState J I:=.inr (n+1,i)
    have base : f x=height g x-M := max_eq_left (by by_contra! no; exact z (max_eq_right no.le))
    have est (l : L) : ((Q.events.speed:ℝ)*(Q.mark i l:ℝ))*Q.shift g i l≤
        (Q.events.rate x l:ℝ)*(f (Q.events.move x l)-f x) := by
      rw [Q.rate,NNReal.coe_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [←Q.height_step g n i l,base]
      linarith only [le_max_left (height g (Q.events.move x l)-M) 0]
    apply le_trans _ (Finset.sum_le_sum (fun l _ => est l))
    simp only [mul_assoc,←Finset.mul_sum,eg]; exact mul_nonneg Q.events.speed.coe_nonneg h
  have init : f o=0:=low o ho
  obtain ⟨n,hn⟩:=exists_nat_gt (M-g i)
  have eq:=Q.events.subharmonic_zero_on_path μ inv f nn o init hc steps drift
    (Q.events.positive_atom_of_reach μ inv o to_o) _ (ray n)
  have gt : 0<(n:ℝ)+g i-M := by linarith
  exact (lt_max_of_lt_left gt).ne' eq

omit [DecidableEq I] in
theorem necessary_of_corrector {δ : ℝ} (g : I → ℝ) (eg : ∀ i,(∑ l,(Q.mark i l:ℝ)*Q.shift g i l)=δ)
    (reach : Q.events.Communicates)
    (μ : Measure (StripState J I)) [IsProbabilityMeasure μ] (inv : Q.events.kernel.Invariant μ) :
    δ<0 := by
  let i:=Classical.arbitrary I
  let o : StripState J I:=.inr (0,i)
  exact Q.necessary_on_ray g eg i o (by simp [o,bottom]) (fun x => reach x o) (fun _ => reach o _) μ inv

theorem drift_necessary (π : I → ℝ) (unit : ∑ i,π i=1) (stat : π ᵥ* Q.background=π)
    (conn : Q.phaseConnected) (reach : Q.events.Communicates)
    (μ : Measure (StripState J I)) [IsProbabilityMeasure μ] (inv : Q.events.kernel.Invariant μ) :
    π ⬝ᵥ Q.drift<0 := by
  obtain ⟨g,eg⟩:=Q.corrected π unit stat conn
  exact Q.necessary_of_corrector g eg reach μ inv

theorem stationary_iff (π : I → ℝ) (unit : ∑ i,π i=1) (stat : π ᵥ* Q.background=π)
    (conn : Q.phaseConnected) (reach : Q.events.Communicates) :
    (∃ μ : Measure (StripState J I),IsProbabilityMeasure μ ∧
      ∀ t,(Uniformization.transition Q.events.kernel Q.events.speed t).Invariant μ) ↔ π ⬝ᵥ Q.drift<0 := by
  constructor
  · rintro ⟨μ,prob,inv⟩; let :=prob
    exact Q.drift_necessary π unit stat conn reach μ ((Uniformization.invariant_iff _ Q.events.positive μ).mp inv)
  · exact Q.stable π unit stat conn

end LeanQueueingTheory.Markov.QuasiBirthDeath.Strip

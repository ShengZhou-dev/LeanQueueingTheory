import LeanQueueingTheory.Queue.ReservedPerformance

/-! # Autonomous immediate traffic for movable boundaries and full preemption -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open Markov QuasiBirthDeath MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal
variable {s : ℕ} (P : Pool s) (m : ℕ) (borrow : Bool)

theorem immediate_generator (rule : borrow=false ∨ m=s) (g : Fin (s+1) → ℝ) (x : ReservedState s) :
    let j:=(coordinates s _ x).2
    (P.policyStrip m borrow).events.generator ((g ∘ Prod.snd) ∘ coordinates s _) x=
      birth₂ m P.lossArrival j*(g (up j)-g j)+((j.val:ℝ)*P.lossService)*(g (down j)-g j) := by
  change (coordinateEvents _ s).generator _ x=_
  rw [coordinate_generator]
  generalize coordinates s (Fin (s+1)) x=y
  rcases y with ⟨i,j⟩
  simp only [BoundedEvents.generator,Fin.sum_univ_four]
  have term : (((if accepts m (i,j) then P.lossArrival else 0):ℝ≥0):ℝ)*
      (g (if borrow=false ∧ i<s ∧ m≤j.val then j else up j)-g j)=
      birth₂ m P.lossArrival j*(g (up j)-g j) := by
    by_cases below : j.val<m
    · simp [birth₂,below,accepts,not_le.mpr below]
    · by_cases free : i+j.val<s
      · have lock : borrow=false := rule.resolve_right (fun h => by rw [h] at below; omega)
        simp [birth₂,below,accepts,free,lock,show i<s by omega,Nat.le_of_not_gt below]
      · simp [birth₂,below,accepts,free]
  convert! term |> congrArg (· + ((j.val:ℝ)*P.lossService)*(g (down j)-g j)) using 1
  simp [channelRule,reserved,events,apply_ite Prod.snd,apply_ite g]

def phaseAt (x : ReservedState s) := (coordinates s _ x).2

theorem immediate_marginal (hm : m≤s) (rule : borrow=false ∨ m=s)
    (π : Measure (ReservedState s)) [IsProbabilityMeasure π] (stat : (P.policyStrip m borrow).events.kernel.Invariant π)
    (f : Fin (s+1) → ℝ) : (∫ x,f (phaseAt x) ∂π)=P.phaseProb m ⬝ᵥ f := by
  let V:=P.reservedStrip m
  obtain ⟨g,eg⟩:=corrector_of_harmonic V.background
    (harmonic_attractor _ V.background_nonneg V.background_rows 0 (P.background_reaches_zero m))
    (P.phaseProb m) f (P.phaseProb_total hm) (P.phase_stationary m hm)
  have bounded (h : Fin (s+1) → ℝ) : Integrable (fun x : ReservedState s => h (phaseAt x)) π := by
    apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ j,‖h j‖)
    exact ae_of_all _ (fun x => Finset.single_le_sum (fun j _ => norm_nonneg (h j)) (Finset.mem_univ (phaseAt x)))
  have test:=(P.policyStrip m borrow).events.invariant_test π stat ((g ∘ Prod.snd) ∘ coordinates s _) (bounded g)
  have eq (x : ReservedState s) :
      (P.policyStrip m borrow).events.generator ((g ∘ Prod.snd) ∘ coordinates s _) x=
        (P.events.speed:ℝ)*(P.phaseProb m ⬝ᵥ f-f (phaseAt x)) := by
    rw [P.immediate_generator m borrow rule,←P.saturated_background]
    congr 1
    change (V.background *ᵥ g) (phaseAt x)-g (phaseAt x)=_
    linarith only [eg (phaseAt x)]
  simp_rw [eq] at test
  rw [integral_const_mul,integral_sub (integrable_const _) (bounded f),integral_const] at test
  simp only [probReal_univ,one_smul] at test
  exact (sub_eq_zero.mp ((mul_eq_zero.mp test).resolve_left (NNReal.coe_pos.mpr P.events.positive).ne')).symm

theorem autonomous_blocking (hm : m≤s) (rule : borrow=false ∨ m=s)
    (π : Measure (ReservedState s)) [IsProbabilityMeasure π] (stat : (P.policyStrip m borrow).events.kernel.Invariant π) :
    π.real {x | rejected m borrow x}=ErlangLoss.blocking P.load₂ m := by
  let A : Set (ReservedState s):={x | rejected m borrow x}
  let f (j : Fin (s+1)) : ℝ:=if j.val<m then 0 else 1
  have same (x : ReservedState s) : f (phaseAt x)=A.indicator (fun _ => (1:ℝ)) x := by
    have test : x∈A ↔ ¬(phaseAt x).val<m := by
      change (m ≤ (coordinates s _ x).2.val ∧ (borrow=false ∨ s ≤ (coordinates s _ x).1+(coordinates s _ x).2.val)) ↔ _
      unfold phaseAt
      rcases rule with z|z
      · simp [z]
      · subst m; omega
    by_cases h : (phaseAt x).val<m
    · rw [Set.indicator_of_notMem (fun hx => test.mp hx h)]; simp [f,h]
    · rw [Set.indicator_of_mem (test.mpr h)]; simp [f,h]
  have h:=P.immediate_marginal m borrow hm rule π stat f
  simp_rw [same] at h
  rw [integral_indicator_const _ MeasurableSet.of_discrete] at h
  simp only [smul_eq_mul,mul_one] at h
  have e (j : Fin (s+1)) : P.phaseProb m j*f j=P.phaseProb m j-(if j.val<m then P.phaseProb m j else 0) := by
    by_cases h : j.val<m <;> simp [f,h]
  simpa only [dotProduct,e,Finset.sum_sub_distrib,P.phaseProb_total hm,P.admitted_mass hm,sub_sub_cancel] using h

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool

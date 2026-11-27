import LeanQueueingTheory.Queue.ReservedStability

/-! # Movable boundaries and idle-channel borrowing

The two policies agree while the delay class saturates the pool. When
borrowing is disabled, states above the threshold drain into the closed
class. A return path to empty and a ray at phase zero handle those states
as well as a zero arrival rate for either class. -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open Markov QuasiBirthDeath MeasureTheory ProbabilityTheory Matrix
open scoped NNReal
variable {s : ℕ} (P : Pool s) (m : ℕ) (borrow : Bool)

noncomputable def channelRule : BoundedEvents (Population s) (Fin 4) :=
  { P.reserved m with move := fun x l =>
      if borrow=false ∧ x.1<s ∧ m≤x.2.val ∧ l=1 then x else (P.reserved m).move x l }

noncomputable def policyStrip : Strip (Fin s × Fin (s+1)) (Fin (s+1)) (Option (Fin 4)) :=
  { P.reservedStrip m with
    events := coordinateEvents (P.channelRule m borrow) s
    rate := (P.reservedStrip m).rate
    move := by
      intro n i l
      have same : (coordinateEvents (P.channelRule m borrow) s).move (.inr (n+1,i)) l=
          (P.reservedStrip m).events.move (.inr (n+1,i)) l := by
        cases l with
        | none => rfl
        | some k =>
          change (coordinates s _).symm ((P.channelRule m borrow).move (s+(n+1),i) k)=_
          simp only [channelRule,show ¬s+(n+1)<s by omega,false_and,and_false,if_false]
          rfl
      rw [same]; exact (P.reservedStrip m).move n i l }

private theorem drain_policy (x : Population s) : (P.channelRule m borrow).Reaches x (0,0) := by
  by_cases hj : 0<x.2.val
  · apply (drain_policy (x.1,down x.2)).head
    exact ⟨3,mul_pos (Nat.cast_pos.mpr hj) P.loss_pos,by simp [channelRule]; rfl⟩
  · have z : x.2=0 := Fin.ext (by change x.2.val=0; omega)
    by_cases hi : 0<x.1
    · have pos : 0<min x.1 (s-x.2.val) := by simpa [z] using lt_min hi P.servers_pos
      apply (drain_policy (x.1-1,x.2)).head
      exact ⟨2,mul_pos (Nat.cast_pos.mpr pos) P.delay_pos,by simp [channelRule]; rfl⟩
    · exact (show x=(0,0) from Prod.ext (by omega) z) ▸ .refl
termination_by x.1+x.2.val
decreasing_by all_goals first | omega | (change _ + (_ - 1) < _; omega)

private theorem fill_delay (ha : 0<P.delayArrival) (k : ℕ) :
    (P.channelRule m borrow).Reaches (0,0) (k,0) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact ih.tail ⟨0,ha,by simp [channelRule]; rfl⟩

def origin (s : ℕ) : ReservedState s := (coordinates s _).symm (0,0)

theorem policy_drain (x : ReservedState s) : (P.policyStrip m borrow).events.Reaches x (origin s) := by
  change (coordinateEvents (P.channelRule m borrow) s).Reaches x ((coordinates s _).symm (0,0))
  simpa only [Equiv.symm_apply_apply] using coordinate_path (s := s) _
    (P.drain_policy m borrow (coordinates s _ x))

theorem spare_capacity (hm : m≤s) : 0<(s:ℝ)-P.load₂*(1-ErlangLoss.blocking P.load₂ m) := by
  have pos : 0<P.phaseProb m 0 := by simp [phaseProb,ErlangLoss.mass,ErlangLoss.weight,ErlangLoss.normalizer_pos]
  have each (j : Fin (s+1)) : 0≤P.phaseProb m j*((s:ℝ)-j.val) :=
    mul_nonneg measureReal_nonneg (sub_nonneg.mpr (by exact_mod_cast (show j.val≤s by omega)))
  have sum:=Finset.sum_pos' (s := Finset.univ) (f := fun j : Fin (s+1) => P.phaseProb m j*((s:ℝ)-j.val))
    (fun j _ => each j) ⟨0,Finset.mem_univ _,by simpa using mul_pos pos (Nat.cast_pos.mpr P.servers_pos : 0<(s:ℝ))⟩
  simpa only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,P.phaseProb_total hm,one_mul,P.phase_mean hm] using sum

theorem policy_stability (hm : m≤s) :
    (∃ μ : Measure (ReservedState s),IsProbabilityMeasure μ ∧
      ∀ t,(Uniformization.transition (P.policyStrip m borrow).events.kernel P.events.speed t).Invariant μ) ↔
    (P.delayArrival:ℝ)/P.delayService < (s:ℝ)-P.load₂*(1-ErlangLoss.blocking P.load₂ m) := by
  let Q:=P.policyStrip m borrow
  let V:=P.reservedStrip m
  let δ:=P.phaseProb m ⬝ᵥ V.drift
  obtain ⟨g,eg⟩:=V.corrected_of_harmonic _ (P.phaseProb_total hm) (P.phase_stationary m hm)
    (harmonic_attractor V.background V.background_nonneg V.background_rows 0 (P.background_reaches_zero m))
  have shifts (i : Fin (s+1)) : (∑ l,(Q.mark i l:ℝ)*Q.shift g i l)=δ:=eg i
  have h:=P.threshold m hm
  have hv:=NNReal.coe_pos.mpr P.events.positive
  have iff : δ<0 ↔ (P.delayArrival:ℝ)/P.delayService < (s:ℝ)-P.load₂*(1-ErlangLoss.blocking P.load₂ m) := by
    change (P.events.speed:ℝ)*δ=_ at h
    rw [div_lt_iff₀ (NNReal.coe_pos.mpr P.delay_pos)]
    constructor
    · intro neg; nlinarith only [h,mul_neg_of_pos_of_neg hv neg]
    · intro lt; by_contra! nonneg; nlinarith only [h,mul_nonneg hv.le nonneg,lt]
  constructor
  · rintro ⟨μ,hμ,stat⟩
    rcases eq_or_lt_of_le (show 0≤P.delayArrival from zero_le) with z|ha
    · simpa [←z] using P.spare_capacity m hm
    let e:=coordinates s (Fin (s+1))
    let o:=e.symm (0,0)
    have low : o∈Strip.bottom (Fin s × Fin (s+1)) (Fin (s+1)) := by
      simp [o,e,coordinates,P.servers_pos,Strip.bottom]
    apply iff.mp (Q.necessary_on_ray g shifts 0 o low ?_ ?_ μ ((Uniformization.invariant_iff _ Q.events.positive μ).mp stat))
    · intro x
      change (coordinateEvents (P.channelRule m borrow) s).Reaches x ((coordinates s _).symm (0,0))
      simpa only [e,Equiv.symm_apply_apply] using coordinate_path (s := s) _ (P.drain_policy m borrow (e x))
    · intro n
      have goal:=coordinate_path (s := s) _ (P.fill_delay m borrow ha (s+n))
      exact (show e.symm (s+n,0)=Sum.inr (n,0) by simp [e,coordinates]) ▸ goal
  · intro lt; exact Q.stable_of_corrector g shifts (iff.mpr lt)

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool

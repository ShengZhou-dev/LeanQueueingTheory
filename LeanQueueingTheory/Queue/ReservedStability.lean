import LeanQueueingTheory.Queue.ReservedErlang
import LeanQueueingTheory.Queue.ReservedReach

/-! # The stability threshold with partial preemption -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open Markov QuasiBirthDeath MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal
variable {s : ℕ} (P : Pool s) (m : ℕ)

private theorem scaled_marks (j : Fin (s+1)) (v : Option (Fin 4) → ℝ) (idle : v none=0) :
    (P.events.speed:ℝ)*(∑ l,((P.reservedStrip m).mark j l:ℝ)*v l)=
      ∑ l : Fin 4,(P.bulkRates m j l:ℝ)*v (some l) := by
  rw [Fintype.sum_option,idle,mul_zero,zero_add,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _
  rw [P.mark_some,NNReal.coe_div,←mul_assoc,mul_comm (P.events.speed:ℝ),div_mul_cancel₀ _ (NNReal.coe_pos.mpr P.events.positive).ne']

theorem saturated_background (g : Fin (s+1) → ℝ) (j : Fin (s+1)) :
    (P.events.speed:ℝ)*(((P.reservedStrip m).background *ᵥ g) j-g j)=
      birth₂ m P.lossArrival j*(g (up j)-g j)+((j.val:ℝ)*P.lossService)*(g (down j)-g j) := by
  rw [(P.reservedStrip m).background_increment,P.scaled_marks _ _ _ (by exact sub_self _),Fin.sum_univ_four]
  change _*(g j-g j)+((if j.val<m then P.lossArrival else 0):ℝ≥0).toReal*(g (up j)-g j)+
    _*(g j-g j)+((j.val:ℝ≥0)*P.lossService).toReal*(g (down j)-g j)=_
  rw [apply_ite NNReal.toReal]; simp [birth₂]

theorem phase_stationary (hm : m≤s) : P.phaseProb m ᵥ* (P.reservedStrip m).background=P.phaseProb m := by
  have test (g : Fin (s+1) → ℝ) : (P.phaseProb m ᵥ* (P.reservedStrip m).background) ⬝ᵥ g=P.phaseProb m ⬝ᵥ g := by
    rw [←dotProduct_mulVec]
    have h:=P.phase_test hm g
    simp_rw [←P.saturated_background] at h
    have e (j : Fin (s+1)) : P.phaseProb m j*((P.events.speed:ℝ)*(((P.reservedStrip m).background *ᵥ g) j-g j))=
        (P.events.speed:ℝ)*(P.phaseProb m j*(((P.reservedStrip m).background *ᵥ g) j)-P.phaseProb m j*g j) := by ring
    simp_rw [e,←Finset.mul_sum,Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (NNReal.coe_pos.mpr P.events.positive).ne')
  ext j
  simpa [dotProduct,mul_ite] using test (fun k => if k=j then 1 else 0)

theorem saturated_drift (j : Fin (s+1)) :
    (P.events.speed:ℝ)*(P.reservedStrip m).drift j=P.delayArrival-((s:ℝ)-j.val)*P.delayService := by
  unfold Strip.drift
  rw [P.scaled_marks _ _ _ (by change ((0:ℤ):ℝ)=_; simp),Fin.sum_univ_four]
  have le : j.val≤s := by omega
  change (P.delayArrival:ℝ)*(1:ℤ)+_*(0:ℤ)+((s-j.val:ℕ):ℝ)*P.delayService*(-1:ℤ)+_*(0:ℤ)=_
  simp only [Int.cast_one,Int.cast_zero,Int.cast_neg,
    mul_one,mul_zero,add_zero,mul_neg_one,Nat.cast_sub le,sub_eq_add_neg]

theorem threshold (hm : m≤s) :
    (P.events.speed:ℝ)*(P.phaseProb m ⬝ᵥ (P.reservedStrip m).drift)=
      P.delayArrival-P.delayService*((s:ℝ)-P.load₂*(1-ErlangLoss.blocking P.load₂ m)) := by
  simp only [dotProduct,Finset.mul_sum]
  have each (j : Fin (s+1)) : (P.events.speed:ℝ)*(P.phaseProb m j*(P.reservedStrip m).drift j)=
      P.phaseProb m j*((P.delayArrival:ℝ)-s*P.delayService)+P.phaseProb m j*j.val*P.delayService := by
    rw [mul_left_comm,P.saturated_drift]; ring
  simp only [each,Finset.sum_add_distrib,←Finset.sum_mul,P.phaseProb_total hm,P.phase_mean hm,one_mul]
  ring

abbrev ReservedState (s : ℕ) := StripState (Fin s × Fin (s+1)) (Fin (s+1))

/-- For positive offered rates the physical pool is irreducible. The
saturated background may have transient states above m. Formula (7.6.23)
uses the equilibrium of its unique closed class. -/
theorem reserved_stable_iff (hm : m≤s) (hl : 0<P.lossArrival) (ha : 0<P.delayArrival) :
    (∃ μ : Measure (ReservedState s),IsProbabilityMeasure μ ∧
      ∀ t,(Uniformization.transition (P.reservedStrip m).events.kernel P.events.speed t).Invariant μ) ↔
    (P.delayArrival:ℝ)/P.delayService < (s:ℝ)-P.load₂*(1-ErlangLoss.blocking P.load₂ m) := by
  change (∃ μ : Measure (ReservedState s),IsProbabilityMeasure μ ∧ ∀ t,(Uniformization.transition _ (P.reservedStrip m).events.speed t).Invariant μ) ↔ _
  rw [(P.reservedStrip m).stationary_of_attractor 0 (P.background_reaches_zero m) _ (P.phaseProb_total hm)
    (P.phase_stationary m hm) (P.strip_communicates m hl ha),div_lt_iff₀ (NNReal.coe_pos.mpr P.delay_pos)]
  have h:=P.threshold m hm
  have hv:=NNReal.coe_pos.mpr P.events.positive
  constructor
  · intro neg; nlinarith only [h,mul_neg_of_pos_of_neg hv neg]
  · intro lt; by_contra! nonneg; nlinarith only [h,mul_nonneg hv.le nonneg,lt]

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool

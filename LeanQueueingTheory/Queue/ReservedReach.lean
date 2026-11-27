import LeanQueueingTheory.Queue.ReservedChannels
import LeanQueueingTheory.Markov.PhaseAttractor

/-! # Communication of the physical pool and its transient background phases -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open Markov QuasiBirthDeath
open scoped NNReal
variable {s : ℕ} (P : Pool s) (m : ℕ)

private abbrev path := Relation.ReflTransGen (fun x y : Population s =>
  ∃ l,0<(P.reserved m).rate x l ∧ (P.reserved m).move x l=y)

private theorem empty_path (x : Population s) : P.path m x (0,0) := by
  by_cases hj : 0<x.2.val
  · apply (empty_path (x.1,down x.2)).head
    exact ⟨3,mul_pos (Nat.cast_pos.mpr hj) P.loss_pos,rfl⟩
  · have zero : x.2=0 := Fin.ext (by change x.2.val=0; omega)
    by_cases hi : 0<x.1
    · have pos : 0<min x.1 (s-x.2.val) := by simpa [zero] using lt_min hi P.servers_pos
      apply (empty_path (x.1-1,x.2)).head
      exact ⟨2,mul_pos (Nat.cast_pos.mpr pos) P.delay_pos,rfl⟩
    · exact (show x=(0,0) by exact Prod.ext (by omega) zero) ▸ .refl
termination_by x.1+x.2.val
decreasing_by all_goals first | omega | (change _ + (_ - 1) < _; omega)

private theorem fill_offered (hl : 0<P.lossArrival) (j : Fin (s+1)) : P.path m (0,0) (0,j) := by
  by_cases h : j.val=0
  · exact (show j=0 from Fin.ext h) ▸ .refl
  · let k:=down j
    have free : accepts m ((0,k) : Population s) := Or.inl (by change 0+(j.val-1)<s; omega)
    have upk : up k=j := Fin.ext (by change min (j.val-1+1) s=j.val; omega)
    apply (fill_offered hl k).tail
    exact ⟨1,by change 0<(if accepts m ((0,k) : Population s) then P.lossArrival else 0); rwa [if_pos free],
      Prod.ext rfl upk⟩
termination_by j.val
decreasing_by change _ - 1 < _; omega

theorem reserved_communicates (hl : 0<P.lossArrival) (ha : 0<P.delayArrival) : (P.reserved m).Communicates := by
  rintro x ⟨i,j⟩
  apply (P.empty_path m x).trans
  induction i with
  | zero => exact P.fill_offered m hl j
  | succ i ih => exact ih.tail ⟨0,ha,rfl⟩

theorem strip_communicates (hl : 0<P.lossArrival) (ha : 0<P.delayArrival) : (P.reservedStrip m).events.Communicates :=
  coordinate_reach _ (P.reserved_communicates m hl ha)

theorem mark_some (j : Fin (s+1)) (l : Fin 4) : (P.reservedStrip m).mark j (some l)=P.bulkRates m j l/P.events.speed := by
  change (P.reserved m).rate (s+1,j) l/_=_
  rw [P.saturated_rates]; rfl

theorem background_reaches_zero (j : Fin (s+1)) :
    Relation.ReflTransGen (fun i k => 0<(P.reservedStrip m).background i k) j 0 := by
  by_cases z : j.val=0
  · exact (show j=0 from Fin.ext z) ▸ .refl
  · apply (background_reaches_zero (down j)).head
    apply (P.reservedStrip m).phase_edge j (some 3)
    rw [P.mark_some]
    exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)) P.loss_pos) P.events.positive
termination_by j.val
decreasing_by change _ - 1 < _; omega

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool

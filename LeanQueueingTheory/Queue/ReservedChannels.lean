import LeanQueueingTheory.Queue.MixedPopulation
import LeanQueueingTheory.Markov.LevelCoordinates

/-! # Shared channels with partial preemptive resume (§7.6.2)

The threshold m is the maximum number of immediate customers that can
preempt in a full pool. Any free channel is available to either class.
The finite boundary retains every feasible environment, including the
phases above m that become transient when all delay channels are busy. -/
namespace LeanQueueingTheory.Queue.MixedDelayLoss.Pool
open Markov QuasiBirthDeath
open scoped NNReal
variable {s : ℕ} (P : Pool s)

def accepts (m : ℕ) (x : Population s) := x.1+x.2.val<s ∨ x.2.val<m
instance (m : ℕ) (x : Population s) : Decidable (accepts m x) := inferInstanceAs (Decidable (_ ∨ _))

noncomputable def reserved (m : ℕ) : BoundedEvents (Population s) (Fin 4) where
  rate x := ![P.delayArrival,if accepts m x then P.lossArrival else 0,
    (min x.1 (s-x.2.val):ℕ)*P.delayService,(x.2.val:ℝ≥0)*P.lossService]
  move := P.events.move
  speed := P.events.speed
  positive := P.events.positive
  bound x := by
    rw [Fin.sum_univ_four]
    change P.delayArrival + (if accepts m x then P.lossArrival else 0) +
      (min x.1 (s-x.2.val):ℕ)*P.delayService + (x.2.val:ℝ≥0)*P.lossService ≤ _
    have h1 : min x.1 (s-x.2.val)≤s := (min_le_right ..).trans (Nat.sub_le ..)
    have h2 : x.2.val≤s := by omega
    have hl : (if accepts m x then P.lossArrival else 0)≤P.lossArrival := by split <;> simp
    change _≤1+P.delayArrival+P.lossArrival+s*P.delayService+s*P.lossService
    calc
      _ ≤ P.delayArrival+P.lossArrival+s*P.delayService+s*P.lossService := by gcongr
      _ ≤ _ := by grw [le_add_left (a := P.delayArrival) (b := 1) le_rfl]

noncomputable def bulkRates (m : ℕ) (j : Fin (s+1)) : Fin 4 → ℝ≥0 :=
  ![P.delayArrival,if j.val<m then P.lossArrival else 0,(s-j.val:ℕ)*P.delayService,(j.val:ℝ≥0)*P.lossService]

theorem saturated_rates (m k : ℕ) (i : Fin (s+1)) (l : Fin 4) :
    (P.reserved m).rate (s+k,i) l=P.bulkRates m i l := by
  have free : ¬s+k+i.val<s := by omega
  have room : s-i.val≤s+k := by omega
  fin_cases l
  · rfl
  · change (if accepts m (s+k,i) then _ else _) = _
    simp [accepts,free,bulkRates]
  · change ((min (s+k) (s-i.val) : ℕ) : ℝ≥0)*_=_
    rw [min_eq_right room]; rfl
  · rfl

def phaseMove (j : Fin (s+1)) : Fin 4 → Fin (s+1) := ![j,up j,j,down j]
def levelMove : Fin 4 → ℤ := ![1,0,-1,0]

noncomputable def reservedStrip (m : ℕ) : Strip (Fin s × Fin (s+1)) (Fin (s+1)) (Option (Fin 4)) :=
  naturalStrip (P.reserved m) s (P.bulkRates m) phaseMove (fun _ => levelMove)
    (by intro i l; fin_cases l <;> decide)
    (fun n i l => P.saturated_rates m (n+1) i l)
    (by intro n i l; fin_cases l
        · exact ⟨n+2,by rfl,by change (_:ℤ)-_=1; push_cast; ring⟩
        · exact ⟨n+1,rfl,by change (_:ℤ)-_=0; exact sub_self _⟩
        · exact ⟨n,Prod.ext (by change s+(n+1)-1=s+n; omega) rfl,by change (_:ℤ)-_= -1; push_cast; ring⟩
        · exact ⟨n+1,rfl,by change (_:ℤ)-_=0; exact sub_self _⟩)

end LeanQueueingTheory.Queue.MixedDelayLoss.Pool

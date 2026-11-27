import LeanQueueingTheory.Network.ServiceOrder
import Mathlib.Probability.Distributions.Uniform

/-! # Traffic balance after deleting a job and before admitting its successor

The intermediate configuration is shared by the two operations, including
feedback to the same center. The population multiplier may depend on the
routing chain. All sums are of nonnegative terms.
-/
namespace LeanQueueingTheory.Network.BCMP.ServiceOrder
open scoped ENNReal NNReal
variable {S K : Type*}

noncomputable def expect {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) := ∑' a, p a * f a

theorem expect_bind {α β : Type*} (p : PMF α) (q : α → PMF β) (f : β → ℝ≥0∞) :
    expect (p.bind q) f = expect p (fun a => expect (q a) f) := by
  simp only [expect,PMF.bind_apply,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left,mul_assoc]
  exact ENNReal.tsum_comm

theorem expect_map {α β : Type*} (p : PMF α) (q : α → β) (f : β → ℝ≥0∞) :
    expect (p.map q) f = expect p (fun a => f (q a)) := by
  classical
  rw [PMF.map,expect_bind]
  simp [expect,PMF.pure_apply,ite_mul]

structure Ports (S K : Type*) where
  Live : S → Type
  Rank : S → K → Type
  draw : ∀ y k, PMF (Rank y k)
  fill : Side → (Σ y, Σ k, Rank y k) ≃ (Σ x, Live x)

namespace Ports
variable (P : Ports S K)
abbrev Gap := Σ y, Σ k, P.Rank y k
abbrev Face := Σ x, P.Live x

def origin (e : P.Face) : P.Gap := (P.fill .completion).symm e

noncomputable def after (R : K → PMF K) (e : P.Face) (f : P.Face → ℝ≥0∞) :=
  let u := P.origin e
  expect (R u.2.1) fun l => expect (P.draw u.1 l) fun a => f (P.fill .admission ⟨u.1,l,a⟩)

variable (θ : K → ℝ≥0∞) (R : K → PMF K) (base : S → K → ℝ≥0∞)
  (mass : P.Face → ℝ≥0∞)

/-- The two local insertion identities, one at each of the arrival and
departure faces, express the flux in terms of the shorter configuration. -/
def Factors := ∀ s (u : P.Gap), mass (P.fill s u) = base u.1 u.2.1 * θ u.2.1 * P.draw u.1 u.2.1 u.2.2

private theorem disintegrate (localFlux : P.Factors θ base mass) (s : Side) (f : P.Face → ℝ≥0∞) :
    (∑' e, mass e * f e) = ∑' y, ∑' k, base y k * θ k *
      expect (P.draw y k) (fun a => f (P.fill s ⟨y,k,a⟩)) := by
  rw [← (P.fill s).tsum_eq (fun e => mass e * f e)]
  unfold Factors at localFlux
  simp only [localFlux,ENNReal.tsum_sigma',expect,← ENNReal.tsum_mul_left,mul_assoc]

theorem traffic_balance (localFlux : P.Factors θ base mass)
    (traffic : ∀ l, (∑' k, θ k * R k l) = θ l)
    (chain : ∀ y k l, R k l ≠ 0 → base y k = base y l) (f : P.Face → ℝ≥0∞) :
    (∑' e, mass e * P.after R e f) = ∑' e, mass e * f e := by
  rw [P.disintegrate θ base mass localFlux .completion,
    P.disintegrate θ base mass localFlux .admission]
  apply tsum_congr
  intro y
  let g := fun l => expect (P.draw y l) (fun a => f (P.fill .admission ⟨y,l,a⟩))
  have h (k : K) (r : P.Rank y k) : P.after R (P.fill .completion ⟨y,k,r⟩) f =
      expect (R k) g := by
    have eq : P.origin (P.fill .completion ⟨y,k,r⟩) = ⟨y,k,r⟩ := (P.fill .completion).symm_apply_apply _
    unfold after
    rw [eq]
  simp only [h,expect,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
  change (∑' k, base y k * θ k * ∑' l, R k l * g l) = ∑' l, base y l * θ l * g l
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro l
  rw [← traffic l,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro k
  by_cases z : R k l = 0
  · simp [z]
  · rw [chain y k l z]; ac_rfl

end Ports
end LeanQueueingTheory.Network.BCMP.ServiceOrder

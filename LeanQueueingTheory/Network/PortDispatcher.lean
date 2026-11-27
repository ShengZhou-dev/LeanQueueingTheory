import LeanQueueingTheory.Network.PortTraffic
import LeanQueueingTheory.Network.ServiceSplice

/-! # A residual-work dispatcher built from class routing and admission ranks -/
namespace LeanQueueingTheory.Network.BCMP.ServiceOrder.Ports
open MeasureTheory ProbabilityTheory ResidualNetwork
open scoped ENNReal
variable {S K : Type*} {P : Ports S K} {C : S → Cell}

abbrev Outcome (C : S → Cell) (x : S) (j : Position (C x)) :=
  Σ y : S, Σ l : Position (C y), Transfer (C x) (C y) j l

instance {A B : Cell} (j : Position A) (l : Position B) : Countable (Transfer A B j l) :=
  Function.Injective.countable (f := fun t => t.pick.toFun) (by
    rintro ⟨a,h⟩ ⟨b,k⟩ eq
    have : a = b := DFunLike.coe_injective eq
    cases this; rfl)

structure Physical (P : Ports S K) (C : S → Cell) where
  tag : ∀ x, P.Live x ↪ Position (C x)
  idle : ∀ x j, j ∉ Set.range (tag x) → (C x).speed j = 0
  transfer : ∀ (e : P.Face) (l : K) (r : P.Rank (P.origin e).1 l),
    let a := P.fill .admission ⟨(P.origin e).1,l,r⟩
    Transfer (C e.1) (C a.1) (tag e.1 e.2) (tag a.1 a.2)

namespace Physical
variable (M : Physical P C) (R : K → PMF K)

noncomputable def moves (e : P.Face) : PMF (Outcome C e.1 (M.tag e.1 e.2)) :=
  (R (P.origin e).2.1).bind fun l => (P.draw (P.origin e).1 l).map fun r =>
    let a := P.fill .admission ⟨(P.origin e).1,l,r⟩
    ⟨a.1,M.tag a.1 a.2,M.transfer e l r⟩

open Classical in
noncomputable def choose (x : S) (j : Position (C x)) : PMF (Outcome C x j) :=
  if h : ∃ a, M.tag x a = j then h.choose_spec ▸ M.moves R ⟨x,h.choose⟩
  else PMF.pure ⟨x,j,Transfer.refresh (C x) j⟩

theorem choose_tag (x : S) (a : P.Live x) : M.choose R x (M.tag x a) = M.moves R ⟨x,a⟩ := by
  let h : ∃ b, M.tag x b = M.tag x a := ⟨a,rfl⟩
  unfold choose
  rw [dif_pos h]
  have aux (b : P.Live x) (hb : M.tag x b = M.tag x a) :
      (hb ▸ M.moves R ⟨x,b⟩) = M.moves R ⟨x,a⟩ := by
    have e := (M.tag x).injective hb
    subst b; rfl
  exact aux h.choose h.choose_spec

noncomputable def dispatcher : Dispatcher C (Outcome C) where
  choice := M.choose R
  destination _ _ h := h.1
  tag _ _ h := h.2.1
  transfer _ _ h := h.2.2

noncomputable def mass (w : S → ℝ≥0∞) (e : P.Face) :=
  w e.1 * ENNReal.ofReal ((C e.1).speed (M.tag e.1 e.2))

theorem sum_positions (w : S → ℝ≥0∞) (f : ∀ x, Position (C x) → ℝ≥0∞) :
    (∑' x, w x * ∑ j, ENNReal.ofReal ((C x).speed j) * f x j) =
      ∑' e : P.Face, M.mass w e * f e.1 (M.tag e.1 e.2) := by
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro x
  simp only [mass,mul_assoc,ENNReal.tsum_mul_left]
  congr 1
  let F := fun j => ENNReal.ofReal ((C x).speed j) * f x j
  suffices eq : (∑' b, F (M.tag x b)) = ∑' j, F j by simpa [F,tsum_fintype] using eq.symm
  apply (M.tag x).injective.tsum_eq
  intro j hj
  by_contra absent
  exact hj (by simp [F,M.idle x j absent])

variable [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]

omit [MeasurableSingletonClass S] [MeasurableSpace S] [Countable S] in
theorem balanced (w : S → ℝ≥0∞) (θ : K → ℝ≥0∞) (base : S → K → ℝ≥0∞)
    (factor : P.Factors θ base (M.mass w)) (traffic : ∀ l, (∑' k, θ k * R k l) = θ l)
    (chain : ∀ y k l, R k l ≠ 0 → base y k = base y l) : (M.dispatcher R).Balanced w := by
  intro g
  rw [M.sum_positions w,M.sum_positions w]
  let f := fun e : P.Face => g e.1 (M.tag e.1 e.2)
  convert P.traffic_balance θ R base (M.mass w) factor traffic chain f using 1
  apply tsum_congr
  intro e
  congr 1
  change expect (M.choose R e.1 (M.tag e.1 e.2)) (fun o => g o.1 o.2.1) = P.after R e f
  rw [M.choose_tag,moves,expect_bind]
  simp only [expect_map,after,f]

theorem product_stationary (w : S → ℝ≥0∞) [IsFiniteMeasure (eventLaw C w true)]
    (θ : K → ℝ≥0∞) (base : S → K → ℝ≥0∞)
    (factor : P.Factors θ base (M.mass w)) (traffic : ∀ l, (∑' k, θ k * R k l) = θ l)
    (chain : ∀ y k l, R k l ≠ 0 → base y k = base y l)
    {f : State S → ℝ≥0∞} (hf : Measurable f) (bound : ∀ z, f z ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ z, LeanQueueingTheory.Markov.ServiceFlight.future (dynamics C (M.dispatcher R).kernel) f (z,t) ∂timeLaw C w) =
      ∫⁻ z, f z ∂timeLaw C w :=
  (M.dispatcher R).product_stationary w (M.balanced R w θ base factor traffic chain) hf bound ht

end Physical
end LeanQueueingTheory.Network.BCMP.ServiceOrder.Ports

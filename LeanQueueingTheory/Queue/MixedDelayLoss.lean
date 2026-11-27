import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # One delay class and one loss class sharing s identical servers (§4.3.2)

The state is (waiting-or-served customers of class one, admitted customers
of class two). Class two may enter only with a free server. The generator
therefore differs from the two-class loss generator even on the full boundary.
-/
namespace LeanQueueingTheory.Queue.MixedDelayLoss
open MeasureTheory Set

abbrev State := ℕ × ℕ

noncomputable def drift (s : ℕ) (r₁ r₂ μ₁ μ₂ : ℝ) (f : State → ℝ) (x : State) : ℝ :=
  let i := x.1
  let j := x.2
  r₁ * (f (i+1,j)-f x) +
  (if i+j < s then r₂ else 0) * (f (i,j+1)-f x) +
  (min i (s-j) : ℕ) * μ₁ * (f (i-1,j)-f x) +
  (j : ℝ) * μ₂ * (f (i,j-1)-f x)

/-- Above capacity the weighted population has constant drift. Its sign
depends only on the first-class offered load. -/
theorem full_drift (s : ℕ) (r₁ r₂ μ₁ μ₂ : ℝ) (h₂ : μ₂ ≠ 0) (i j : ℕ)
    (hj : j ≤ s) (hfull : s ≤ i+j) :
    drift s r₁ r₂ μ₁ μ₂ (fun x => (x.1 : ℝ) + μ₁/μ₂*x.2) (i,j) = r₁-s*μ₁ := by
  have busy : s-j ≤ i := by omega
  have count : ((s-j : ℕ) : ℝ) + j = s := by exact_mod_cast Nat.sub_add_cancel hj
  have d₁ : ((s-j : ℕ) : ℝ) * ((i-1 : ℕ) - (i : ℝ)) = -((s-j : ℕ) : ℝ) := by
    cases i with
    | zero => simp_all
    | succ i => simp
  have d₂ : (j : ℝ) * ((j-1 : ℕ) - (j : ℝ)) = -(j : ℝ) := by
    cases j <;> simp
  simp only [drift,if_neg (not_lt.mpr hfull),zero_mul, min_eq_right busy,Nat.cast_add,Nat.cast_one]
  field_simp [h₂] at *
  linear_combination μ₂ * μ₁ * d₁ + μ₂ * μ₁ * d₂ - μ₁ * μ₂ * count

/-- A cut at cross-traffic level k+1. Only accepted cross-traffic arrivals
and departures from that exact level contribute to its generator. -/
theorem loss_level_drift (s k : ℕ) (r₁ r₂ μ₁ μ₂ : ℝ) (x : State) :
    drift s r₁ r₂ μ₁ μ₂ (fun y => if k < y.2 then 1 else 0) x =
      (if x.2 = k ∧ x.1+x.2 < s then r₂ else 0) -
      (if x.2 = k+1 then (k+1 : ℕ)*μ₂ else 0) := by
  rcases x with ⟨i,j⟩
  simp only [drift]
  by_cases h : j = k
  · subst j
    simp [show ¬ k < k-1 by omega]
  · by_cases h' : j = k+1
    · subst j; simp [show k < k+1+1 by omega]
    · have a : (k < j+1) ↔ k < j := by omega
      have b : (k < j-1) ↔ k < j := by omega
      simp [h,h',a,b]

/-- In a stationary law the bounded cut test gives the marginal balance of
(4.3.18). This uses the generator's transition rates on both sides of the cut. -/
theorem loss_marginal (s k : ℕ) (r₁ r₂ μ₁ μ₂ : ℝ) (π : Measure State) [IsProbabilityMeasure π]
    (stationary : ∫ x, drift s r₁ r₂ μ₁ μ₂ (fun y => if k < y.2 then 1 else 0) x ∂π = 0) :
    (k+1 : ℕ)*μ₂ * π.real {x | x.2 = k+1} =
      r₂ * π.real {x | x.2 = k ∧ x.1+x.2 < s} := by
  let A : Set State := {x | x.2 = k ∧ x.1+x.2 < s}
  let B : Set State := {x | x.2 = k+1}
  have ha : MeasurableSet A := .of_discrete
  have hb : MeasurableSet B := .of_discrete
  have eq : drift s r₁ r₂ μ₁ μ₂ (fun y => if k < y.2 then 1 else 0) =
      fun x => A.indicator (fun _ => r₂) x - B.indicator (fun _ => (k+1 : ℕ)*μ₂) x := by
    funext x
    simpa only [Set.indicator, A, B, Set.mem_ofPred_eq] using loss_level_drift s k r₁ r₂ μ₁ μ₂ x
  rw [eq,integral_sub ((integrable_const _).indicator ha) ((integrable_const _).indicator hb),
    integral_indicator ha,integral_indicator hb] at stationary
  simp only [setIntegral_const,smul_eq_mul] at stationary
  dsimp [A,B] at stationary
  linarith

/-- With n reserved channels for delay traffic, an immediate customer can
displace one in-service delay customer when fewer than s-n immediate
customers are already being served. The displaced customer remains in
the system, at the head of the waiting line. -/
noncomputable def priorityDrift (s n : ℕ) (r₁ r₂ μ₁ μ₂ : ℝ) (f : State → ℝ) (x : State) : ℝ :=
  drift s r₁ r₂ μ₁ μ₂ f x +
    (if s ≤ x.1+x.2 ∧ x.2 < s-n then r₂ else 0)*(f (x.1,x.2+1)-f x)

theorem displaced (s n i j : ℕ) (hn : j < s-n) (hf : s ≤ i+j) :
    min i (s-j) = min i (s-(j+1)) + 1 := by omega

theorem priority_cut (s n k : ℕ) (r₁ r₂ μ₁ μ₂ : ℝ) (x : State) :
    priorityDrift s n r₁ r₂ μ₁ μ₂ (fun y => if k < y.2 then 1 else 0) x =
      (if x.2 = k ∧ (x.1+x.2 < s ∨ x.2 < s-n) then r₂ else 0) -
      (if x.2 = k+1 then (k+1 : ℕ)*μ₂ else 0) := by
  rw [priorityDrift,loss_level_drift]
  rcases x with ⟨i,j⟩
  dsimp only
  split_ifs <;> first | omega | ring

theorem priority_marginal (s n k : ℕ) (r₁ r₂ μ₁ μ₂ : ℝ)
    (π : Measure State) [IsProbabilityMeasure π]
    (h : ∫ x, priorityDrift s n r₁ r₂ μ₁ μ₂ (fun y => if k < y.2 then 1 else 0) x ∂π = 0) :
    (k+1 : ℕ)*μ₂ * π.real {x | x.2 = k+1} =
      r₂ * π.real {x | x.2 = k ∧ (x.1+x.2 < s ∨ x.2 < s-n)} := by
  let A : Set State := {x | x.2 = k ∧ (x.1+x.2 < s ∨ x.2 < s-n)}
  let B : Set State := {x | x.2 = k+1}
  have ha : MeasurableSet A := .of_discrete
  have hb : MeasurableSet B := .of_discrete
  have eq : priorityDrift s n r₁ r₂ μ₁ μ₂ (fun y => if k < y.2 then 1 else 0) =
      fun x => A.indicator (fun _ => r₂) x - B.indicator (fun _ => (k+1 : ℕ)*μ₂) x := by
    funext x
    simpa only [A,B,Set.indicator,Set.mem_ofPred_eq] using priority_cut s n k r₁ r₂ μ₁ μ₂ x
  rw [eq,integral_sub ((integrable_const _).indicator ha) ((integrable_const _).indicator hb),
    integral_indicator_const _ ha, integral_indicator_const _ hb] at h
  simp only [smul_eq_mul] at h
  dsimp [A,B] at h
  linarith

end LeanQueueingTheory.Queue.MixedDelayLoss

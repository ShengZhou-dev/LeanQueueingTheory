import LeanQueueingTheory.Network.ResidualRouting
import Mathlib.Algebra.BigOperators.Fin

/-! # Word weights and service ranks at the four BCMP centers

At an FCFS center the admission and completion faces are at opposite ends of
the word. The head has the common exponential work law. At a sharing or
infinite-server center the order is auxiliary, and insertion chooses a uniform
rank. A preemptive-resume stack admits and serves at the head.
-/
namespace LeanQueueingTheory.Network.BCMP.ServiceOrder
open scoped NNReal ENNReal
inductive Policy | fifo | stack | sharing | infinite deriving DecidableEq
inductive Side | completion | admission deriving DecidableEq
abbrev Word (C : Type*) := Σ n : ℕ, Fin n → C

def ranks (p : Policy) (n : ℕ) : ℕ :=
  match p with
  | .fifo | .stack => 1
  | .sharing | .infinite => n+1

theorem ranks_pos (p : Policy) (n : ℕ) : 0 < ranks p n := by cases p <;> simp [ranks]
abbrev Rank (p : Policy) (n : ℕ) := Fin (ranks p n)

def spot (p : Policy) {n : ℕ} (r : Rank p n) : Fin (n+1) :=
  match p with
  | .fifo | .stack => 0
  | .sharing | .infinite => r

theorem spot_injective (p : Policy) {n : ℕ} : Function.Injective (spot p (n := n)) := by
  cases p
  · exact fun (a b : Fin 1) _ => Subsingleton.elim a b
  · exact fun (a b : Fin 1) _ => Subsingleton.elim a b
  · exact Function.injective_id
  · exact Function.injective_id

def index (s : Side) (p : Policy) {n : ℕ} (r : Rank p n) : Fin (n+1) :=
  if s = .admission ∧ p = .fifo then Fin.last n else spot p r

variable {C : Type*}
structure Center (C : Type*) where
  policy : Policy
  /-- Total work rate with n+1 jobs. PS and preemptive-resume use unit
  capacity, IS uses n+1, and FCFS allows a population-dependent rate. -/
  capacity : ℕ → ℝ≥0
  capacity_pos : ∀ n, 0 < capacity n
  /-- Mean work in physical service units. The FCFS common mean is
  absorbed into its capacity. -/
  mean : C → ℝ≥0
  mean_pos : ∀ c, 0 < mean c
  fifo_mean : policy = .fifo → ∀ c, mean c = 1

namespace Center
variable (A : Center C)

noncomputable def factor : ℕ → ℝ≥0
  | 0 => 1
  | n+1 => factor n / A.capacity n

noncomputable def weight (θ : C → ℝ≥0) (x : Word C) : ℝ≥0 :=
  A.factor x.1 * ∏ i, (θ (x.2 i) * A.mean (x.2 i))

def insert (s : Side) (x : Word C) (c : C) (r : Rank A.policy x.1) : Word C :=
  ⟨x.1+1,(index s A.policy r).insertNth c x.2⟩

noncomputable def rate {n : ℕ} (x : Fin (n+1) → C) (r : Rank A.policy n) : ℝ≥0 :=
  A.capacity n / ranks A.policy n / A.mean (x (spot A.policy r))

private theorem inserted_mean (s : Side) (x : Word C) (c : C) (r : Rank A.policy x.1) :
    A.mean ((A.insert s x c r).2 (spot A.policy r)) = A.mean c := by
  by_cases h : s = .admission ∧ A.policy = .fifo
  · simp only [A.fifo_mean h.2]
  · simp [insert,index,h]

theorem adjacent (θ : C → ℝ≥0) (s : Side) (x : Word C) (c : C) (r : Rank A.policy x.1) :
    A.weight θ (A.insert s x c r) * A.rate (A.insert s x c r).2 r =
      A.weight θ x * θ c / ranks A.policy x.1 := by
  have prod : (∏ i, θ ((A.insert s x c r).2 i)*A.mean ((A.insert s x c r).2 i)) =
      (θ c*A.mean c) * ∏ i, (θ (x.2 i)*A.mean (x.2 i)) := by
    let j := index s A.policy r
    let b : Fin (x.1+1) → C := j.insertNth c x.2
    let f := fun i => θ (b i)*A.mean (b i)
    change (∏ i, f i) = _
    rw [Fin.prod_univ_succAbove f j]
    simp [f,b]
  simp only [rate,inserted_mean,weight,prod]
  change (A.factor x.1 / A.capacity x.1 * _) * (A.capacity x.1 / _ / A.mean c) = _
  have hc := (A.capacity_pos x.1).ne'
  have hm := (A.mean_pos c).ne'
  have hr : (ranks A.policy x.1 : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (ranks_pos _ _).ne'
  field_simp

/-- Every active position has exactly one rank. The empty word has none. -/
def Live (p : Policy) : ℕ → Type
  | 0 => Fin 0
  | n+1 => Rank p n

instance (p : Policy) (n : ℕ) : Fintype (Live p n) := by
  cases n <;> unfold Live <;> infer_instance

def tag (p : Policy) : (n : ℕ) → Live p n → Fin n
  | 0, r => Fin.elim0 r
  | _+1, r => spot p r

theorem tag_injective (p : Policy) (n : ℕ) : Function.Injective (tag p n) := by
  cases n with
  | zero => exact fun r => Fin.elim0 r
  | succ n => exact spot_injective p

noncomputable def liveRate : (x : Word C) → Live A.policy x.1 → ℝ≥0
  | ⟨0,_⟩,r => Fin.elim0 r
  | ⟨_+1,x⟩,r => A.rate x r

abbrev Face := Σ x : Word C, Live A.policy x.1
abbrev Gap := Σ y : Word C, C × Rank A.policy y.1

/-- Choosing a rank in a shorter word and filling the hole is bijective onto
the service faces, for either the arrival or the departure convention. -/
def fill (s : Side) : A.Gap ≃ A.Face where
  toFun := fun ⟨y,c,r⟩ => ⟨A.insert s y c r,r⟩
  invFun
    | ⟨⟨0,_⟩,r⟩ => Fin.elim0 r
    | ⟨⟨n+1,x⟩,r⟩ =>
      let j := index s A.policy r
      ⟨⟨n,j.removeNth x⟩,x j,r⟩
  left_inv := by
    rintro ⟨⟨n,y⟩,c,r⟩
    simp [insert]
  right_inv := by
    rintro ⟨⟨n,x⟩,r⟩
    cases n with
    | zero => exact Fin.elim0 r
    | succ n => simp [insert]

theorem filled_flux (θ : C → ℝ≥0) (s : Side) (u : A.Gap) :
    A.weight θ ((A.fill s u).1) * A.liveRate (A.fill s u).1 (A.fill s u).2 =
      A.weight θ u.1 * θ u.2.1 / ranks A.policy u.1.1 :=
  A.adjacent θ s u.1 u.2.1 u.2.2

end Center
end LeanQueueingTheory.Network.BCMP.ServiceOrder

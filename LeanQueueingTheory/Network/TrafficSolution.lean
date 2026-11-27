import LeanQueueingTheory.Network.ProductBalance
import LeanQueueingTheory.Markov.TransientRouting

/-! # Traffic equations in an open routing network

Every station must be able to reach the outside. A single leaking row in a
different communicating class does not ensure invertibility.
-/
namespace LeanQueueingTheory.Network.Routing
open Matrix LeanQueueingTheory.Markov
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (R : Routing I)

def matrix : Matrix I I ℝ := fun i j => R.route i j

def Open : Prop := ∀ i, ∃ o, Relation.ReflTransGen (fun i j => 0 < R.route i j) i o ∧ 0 < R.exitProb o

omit [DecidableEq I] in
theorem transient (h : R.Open) : TransientRouting R.matrix where
  nonneg i j := (R.route i j).coe_nonneg
  row_le i := by have := R.row_sum i; have := (R.exitProb i).coe_nonneg; change ∑ j, (R.route i j:ℝ) ≤ 1; linarith
  escapes i := by
    obtain ⟨o,hio,ho⟩ := h i
    exact ⟨o,hio,by have := R.row_sum o; change ∑ j, (R.route o j:ℝ) < 1; linarith [show 0 < (R.exitProb o:ℝ) from ho]⟩

noncomputable def solution (e : I → ℝ≥0) (h : R.Open) (j : I) : ℝ≥0 :=
  ⟨((fun i => (e i:ℝ)) ᵥ* (1-R.matrix)⁻¹) j,
    Finset.sum_nonneg (fun i _ => mul_nonneg (e i).coe_nonneg ((R.transient h).inverse_nonnegative i j))⟩

theorem traffic_iff (e x : I → ℝ≥0) :
    R.Traffic e x ↔ (fun i => (x i:ℝ)) ᵥ* (1-R.matrix) = fun i => (e i:ℝ) := by
  rw [vecMul_sub,vecMul_one,funext_iff]
  apply forall_congr'
  intro j
  change (x j:ℝ) = e j + (∑ i, (x i:ℝ)*R.route i j) ↔
    (x j:ℝ) - (∑ i, (x i:ℝ)*R.route i j) = e j
  constructor <;> intro h <;> linarith

theorem solves (h : R.Open) (e : I → ℝ≥0) : R.Traffic e (R.solution e h) := by
  apply (R.traffic_iff ..).mpr
  change ((fun i => (e i:ℝ)) ᵥ* (1-R.matrix)⁻¹) ᵥ* (1-R.matrix) = _
  rw [vecMul_vecMul,Matrix.nonsing_inv_mul _ ((1-R.matrix).isUnit_iff_isUnit_det.mp (R.transient h).invertible),
    vecMul_one]

theorem unique_solution (h : R.Open) (e : I → ℝ≥0) : ∃! x, R.Traffic e x := by
  refine ⟨R.solution e h,R.solves h e,fun y hy => ?_⟩
  have eq := (R.traffic_iff e y).mp hy
  have hh := congrArg (fun z : I → ℝ => z ᵥ* (1-R.matrix)⁻¹) eq
  simp only [vecMul_vecMul,Matrix.mul_nonsing_inv _ ((1-R.matrix).isUnit_iff_isUnit_det.mp (R.transient h).invertible),
    vecMul_one] at hh
  funext j
  exact Subtype.ext (congrFun hh j)

/-- With one external exit and one isolated feedback loop, positive input
to the loop makes the traffic equations inconsistent. -/
def trapped : Routing Bool where
  route i j := if i && j then 1 else 0
  exitProb i := if i then 0 else 1
  row_sum i := by cases i <;> simp

theorem one_exit_insufficient :
    0 < trapped.exitProb false ∧ ¬∃ x, trapped.Traffic (fun _ => 1) x := by
  refine ⟨by norm_num [trapped],?_⟩
  rintro ⟨x,hx⟩
  have h := hx true
  simp [trapped] at h

end LeanQueueingTheory.Network.Routing

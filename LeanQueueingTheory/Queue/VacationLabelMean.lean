import LeanQueueingTheory.Queue.VacationResidualMean

/-! # Decomposition of total waiting into residual time, setups and preceding services -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory Matrix Set Markov ConservativeGenerator BatchAdmission Stage
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

def predecessors (m : Stage) (n d : ℕ) := ∑ l ∈ Finset.range d,(ahead m n+l)

theorem predecessors_real (m : Stage) (n d : ℕ) : (predecessors m n d:ℝ)=d*(ahead m n:ℝ)+pairs d := by
  simp [predecessors,Nat.cast_sum,Finset.sum_add_distrib,sum_positions]

noncomputable def freshSetup (D : Periods) (m : Stage) := if needsSetup m then periodMean D.setup else 0

theorem fresh_nonneg (D : Periods) (m : Stage) : 0≤freshSetup D m := ite_nonneg (mean_nonneg _) le_rfl

theorem label_mean (D : Periods) (m : Stage) (n d : ℕ) (R : Measure ℝ≥0) [IsFiniteMeasure R] :
    firstMoment (waitingLabels D .customer m n d R)=
      firstMoment R*d + R univ*(d*ENNReal.ofReal (freshSetup D m)+
        (predecessors m n d:ℝ≥0∞)*ENNReal.ofReal (periodMean D.service)) := by
  rw [waitingLabels,first_sum]
  simp only [labels,wait_from_mean,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.sum_mul,predecessors,Nat.cast_sum]
  simp only [freshSetup,apply_ite ENNReal.ofReal,ENNReal.ofReal_zero]
  ring

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
variable (A : Input I (k+1)) (p : Policy) (v : VacationFlow.Policy) (D : Periods) (w : State (k+1) I → ℝ)

noncomputable def serviceMarks (m : Stage) (y : Level (k+1) × I) :=
  ∑ b,∑ j,A.batch j y.2 b*(predecessors m y.1.val (admitted p y.1 (j.val+1)):ℝ)

omit [DecidableEq I] in
theorem service_nonneg (m : Stage) (y : Level (k+1) × I) : 0≤serviceMarks A p m y :=
  Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ => mul_nonneg (A.nonneg j y.2 b) (Nat.cast_nonneg _)

noncomputable def freshCost (m : Stage) (y : Level (k+1) × I) :=
  gain A p y*freshSetup D m+serviceMarks A p m y*periodMean D.service

omit [DecidableEq I] in
theorem fresh_cost_nonneg (m : Stage) (y : Level (k+1) × I) : 0≤freshCost A p D m y :=
  add_nonneg (mul_nonneg (gain_nonneg A p y) (fresh_nonneg D m)) (mul_nonneg (service_nonneg A p m y) (mean_nonneg _))

theorem local_mean (proper : IsUnit (A.jump p 0 0)) (hw : ∀ x,0≤w x) (m : Stage) (y : Level (k+1) × I) :
    let R:=atLevel A p D w m y.1 y.2
    (∑ b,∑ j,ENNReal.ofReal (A.batch j y.2 b)*
      firstMoment (waitingLabels D .customer m y.1.val (admitted p y.1 (j.val+1)) R))=
      firstMoment R*ENNReal.ofReal (gain A p y)+ENNReal.ofReal (levelTime A p D w m y*freshCost A p D m y) := by
  rcases y with ⟨n,a⟩; dsimp only
  let R:=atLevel A p D w m n a
  let d (j : Level (k+1)):=admitted p n (j.val+1)
  let q (j : Level (k+1)):=predecessors m n.val (d j)
  have form (b : I) (j : Level (k+1)) :
      ENNReal.ofReal (A.batch j a b)*firstMoment (waitingLabels D .customer m n.val (d j) R)=
      firstMoment R*ENNReal.ofReal (A.batch j a b*d j)+
      ENNReal.ofReal (levelTime A p D w m (n,a))*(ENNReal.ofReal (A.batch j a b*d j)*ENNReal.ofReal (freshSetup D m)+
        ENNReal.ofReal (A.batch j a b*q j)*ENNReal.ofReal (periodMean D.service)) := by
    rw [label_mean,show R univ=ENNReal.ofReal (levelTime A p D w m (n,a)) from level_mass A p D w hw m n a]
    simp only [ENNReal.ofReal_mul (A.nonneg ..),ENNReal.ofReal_natCast,q]; ring
  change (∑ b,∑ j,ENNReal.ofReal (A.batch j a b)*firstMoment (waitingLabels D .customer m n.val (d j) R))=_
  simp only [form,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  have aggregate (f : Level (k+1) → ℕ) : (∑ b,∑ j,ENNReal.ofReal (A.batch j a b*f j))=
      ENNReal.ofReal (∑ b,∑ j,A.batch j a b*(f j:ℝ)) := by
    have nn (b : I) (j : Level (k+1)) := mul_nonneg (A.nonneg j a b) (Nat.cast_nonneg (α:=ℝ) (f j))
    rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => Finset.sum_nonneg (fun j _ => nn b j))]
    simp only [ENNReal.ofReal_sum_of_nonneg (fun j _ => nn _ j)]
  simp only [aggregate,←gain_rate,d,q,freshCost]
  rw [ENNReal.ofReal_mul (level_nonneg A p D w proper hw m (n,a)),ENNReal.ofReal_add
    (mul_nonneg (gain_nonneg A p (n,a)) (fresh_nonneg D m)) (mul_nonneg (service_nonneg A p m (n,a)) (mean_nonneg D.service)),
    ENNReal.ofReal_mul (gain_nonneg A p _),ENNReal.ofReal_mul (service_nonneg A p _ _)]
  rfl

end LeanQueueingTheory.Queue.VacationBoundary

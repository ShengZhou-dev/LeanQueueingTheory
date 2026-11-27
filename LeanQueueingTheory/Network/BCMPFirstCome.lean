import LeanQueueingTheory.Network.BCMPStation

/-! # A multiclass common-exponential FCFS center with population-dependent speed -/
namespace LeanQueueingTheory.Network.BCMP.FirstCome
open NodeTransfer
open scoped ENNReal NNReal
variable {C : Type*} [DecidableEq C] [Fintype C]
variable (v : C → ℝ≥0) (μ : ℕ → ℝ≥0) (pos : ∀ n,0<μ (n+1))

noncomputable def weight : List C → ℝ≥0∞
  | [] => 1
  | c::x => (v c:ℝ≥0∞)*weight x*(μ (x.length+1):ℝ≥0∞)⁻¹

include pos
omit [Fintype C] [DecidableEq C] in
theorem head_weight (c : C) (x : List C) :
    weight v μ (c::x)*μ (x.length+1)=(v c:ℝ≥0∞)*weight v μ x := by
  rw [weight,mul_assoc,ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr (pos _).ne') ENNReal.coe_ne_top,mul_one]

omit [Fintype C] [DecidableEq C] in
theorem tail_weight (c : C) (x : List C) :
    weight v μ (x++[c])*μ (x.length+1)=(v c:ℝ≥0∞)*weight v μ x := by
  induction x with
  | nil => exact head_weight v μ pos c []
  | cons d x ih =>
    have h := head_weight v μ pos d (x++[c])
    simp only [List.length_append,List.length_singleton] at h
    rw [List.cons_append,List.length_cons,h,weight]
    have k := congrArg (·*(μ (x.length+1):ℝ≥0∞)⁻¹) ih
    rw [mul_assoc,ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr (pos _).ne') ENNReal.coe_ne_top,mul_one] at k
    rw [k]; ac_rfl

def center : Station C (List C) where
  enter c x y := if y=x++[c] then 1 else 0
  leave c x y := if x=c::y then (μ x.length:ℝ≥0∞) else 0
  phase _ _ := 0

omit pos [DecidableEq C] [Fintype C] in
private theorem ending (c d : C) (x u : List C) : x++[c]=u++[d] ↔ x=u ∧ c=d := by
  constructor
  · intro h
    have rev := congrArg List.reverse h
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.cons.injEq] at rev
    exact ⟨List.reverse_injective rev.2,rev.1⟩
  · rintro ⟨rfl,rfl⟩; rfl

omit pos [Fintype C] in
private theorem arrives (c d : C) (u : List C) :
    push (weight v μ) ((center μ).enter d) (u++[c])=if c=d then weight v μ u else 0 := by
  unfold push; simp only [center,ending,mul_ite,mul_one,mul_zero]
  by_cases h : c=d <;> simp [h,tsum_ite_eq']

omit pos in
private theorem leaves (x : List C) : ∑ c,total ((center μ).leave c) x=if x=[] then 0 else (μ x.length:ℝ≥0∞) := by
  cases x with
  | nil => simp [center,total]
  | cons c x =>
    have row (d : C) : total ((center μ).leave d) (c::x)=if c=d then (μ (x.length+1):ℝ≥0∞) else 0 := by
      by_cases h : c=d <;> simp [center,total,List.cons.injEq,h]
    simp [row]

theorem balanced : Balanced (center μ) v (weight v μ) := by
  constructor
  · intro c x; simp [center,total]
  · intro c y; change (∑' x,weight v μ x*(if x=c::y then (μ x.length:ℝ≥0∞) else 0))=_
    simpa only [mul_ite,mul_zero,tsum_ite_eq,List.length_cons] using head_weight v μ pos c y
  · intro y
    have phase : push (weight v μ) (center μ).phase y=0 := by simp [center,push]
    have totalPhase : total (center μ).phase y=0 := by simp [center,total]
    rw [phase,totalPhase,zero_add,zero_add,leaves]
    induction y using List.reverseRecOn with
    | nil => simp [center,push]
    | append_singleton x c _ =>
      simp only [arrives,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,
        List.append_eq_nil_iff,List.cons_ne_self,and_false,if_false,List.length_append,List.length_singleton]
      exact (tail_weight v μ pos c x).symm

end LeanQueueingTheory.Network.BCMP.FirstCome

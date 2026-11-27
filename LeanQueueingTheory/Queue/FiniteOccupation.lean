import LeanQueueingTheory.Queue.FiniteServiceCycle

/-! # Calendar probabilities and blocking from one finite-buffer service cycle -/
namespace LeanQueueingTheory.Queue.FiniteMG1
open MeasureTheory ProbabilityTheory Matrix Markov
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ} (r : ℝ≥0) (D : PeriodLaw)

def high (j : ℕ) (i : Level k) : ℝ := if j < i.val then 1 else 0

private theorem jump_cut (j : Fin k) (i : Level k) :
    ((birth k r).G *ᵥ high j) i=if i.val=j.val then (r:ℝ) else 0 := by
  simp only [birth,smul_mulVec,sub_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
  have h : (offer k *ᵥ high j) i=high j (fill i 1) := by simp [mulVec,dotProduct,offer,ite_mul]
  simp only [Pi.sub_apply,h]; unfold high; dsimp only [fill]; have hj:=j.isLt; have hi:=i.isLt
  split_ifs <;> first | (exfalso; omega) | ring

/-- Expected occupation time at the level with i waiting customers during
service, averaged over the departure-epoch distribution. -/
noncomputable def busyTime (p : Level k → ℝ) (i : Level k) :=
  ∑ x,p x*(birth k r).residual D 0 (start x) i

theorem service_time (p : Level k → ℝ) (hn : ∑ i,p i=1) :
    ∑ i,busyTime r D p i=∫ t,t ∂D.law := by
  unfold busyTime; rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,ConservativeGenerator.time_row,←Finset.sum_mul,hn,one_mul]

private theorem cut_balance (j : Fin k) (x : Level k) :
    (birth k r).residual D 0 (start x) j.castSucc * (r:ℝ)=
      ((embedded k r D)*ᵥ high j) x-high j (start x) := by
  have eq := (birth k r).residual_balance D (θ := 0) le_rfl
  simp [ConservativeGenerator.durationTransform] at eq
  have e := congrFun (congrArg (fun M : Matrix (Level k) (Level k) ℝ => M *ᵥ high j) eq) (start x)
  simp only [←mulVec_mulVec,sub_mulVec,one_mulVec,Pi.sub_apply] at e
  change ((birth k r).residual D 0 *ᵥ ((birth k r).G *ᵥ high j)) (start x)=_ at e
  have ind (a : Level k) : (if a.val=j.val then (r:ℝ) else 0)=(if a=j.castSucc then (r:ℝ) else 0) := by simp [Fin.ext_iff]
  change (∑ a,(birth k r).residual D 0 (start x) a * (((birth k r).G *ᵥ high j) a)) = _ at e
  simp only [jump_cut,ind,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at e
  exact e

theorem occupied_level (j : Fin k) (p : Level k → ℝ) (inv : p ᵥ* embedded k r D=p) :
    busyTime r D p j.castSucc * (r:ℝ)=p j.succ := by
  have next : ∑ x,p x*((embedded k r D)*ᵥ high j) x=∑ x,p x*high j x := by
    change p ⬝ᵥ ((embedded k r D)*ᵥ high j)=p ⬝ᵥ high j
    rw [dotProduct_mulVec,inv]
  have delta (x : Level k) : high j x-high j (start x)=if x=j.succ then 1 else 0 := by
    simp only [high,start,Fin.ext_iff,Fin.val_succ]
    have h:=x.isLt
    split_ifs <;> first | (exfalso; omega) | norm_num
  rw [busyTime,Finset.sum_mul]; simp only [mul_assoc,cut_balance,mul_sub,Finset.sum_sub_distrib,next]
  rw [←Finset.sum_sub_distrib]; simp only [←mul_sub,delta,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- An empty departure starts an exponential idle period with mean 1/r.
Every cycle then has exactly one service with duration law D. -/
noncomputable def cycleTime (p : Level k → ℝ) := p 0/(r:ℝ)+∫ t,t ∂D.law

noncomputable def calendar (p : Level k → ℝ) : Fin (k+2) → ℝ :=
  Fin.cases (p 0/(r:ℝ)/cycleTime r D p) (fun j => busyTime r D p j/cycleTime r D p)

theorem calendar_total (p : Level k → ℝ) (hn : ∑ i,p i=1) (pos : 0<cycleTime r D p) :
    ∑ i,calendar r D p i=1 := by
  rw [Fin.sum_univ_succ]
  simp only [calendar,Fin.cases_zero,Fin.cases_succ,←Finset.sum_div,service_time r D p hn]
  rw [←add_div]; exact div_self pos.ne'

theorem calendar_nonfull (p : Level k → ℝ) (inv : p ᵥ* embedded k r D=p) (hr : 0<r) (j : Level k) :
    calendar r D p j.castSucc=p j/((r:ℝ)*cycleTime r D p) := by
  induction j using Fin.cases with
  | zero => change p 0/(r:ℝ)/_=p 0/_; rw [div_div]
  | succ i =>
    change busyTime r D p i.castSucc/_=p i.succ/_
    rw [←occupied_level r D i p inv]; field_simp

theorem blocking_calendar (p : Level k → ℝ) (hn : ∑ i,p i=1)
    (inv : p ᵥ* embedded k r D=p) (hr : 0<r) (pos : 0<cycleTime r D p) :
    let ρ := (r:ℝ)*∫ t,t ∂D.law
    calendar r D p (Fin.last (k+1))=1-(ρ+p 0)⁻¹ ∧
      ∀ i,calendar r D p i.castSucc=p i/(ρ+p 0) := by
  intro ρ
  have scale : (r:ℝ)*cycleTime r D p=ρ+p 0 := by
    unfold cycleTime; field_simp [show (r:ℝ)≠0 from (NNReal.coe_pos.mpr hr).ne']; dsimp [ρ]; ring
  have h (i) := (calendar_nonfull r D p inv hr i).trans (congrArg (p i / ·) scale)
  refine ⟨?_,h⟩
  have sum:=calendar_total r D p hn pos
  rw [Fin.sum_univ_castSucc] at sum
  simp only [h,←Finset.sum_div,hn,one_div] at sum
  linarith

end LeanQueueingTheory.Queue.FiniteMG1

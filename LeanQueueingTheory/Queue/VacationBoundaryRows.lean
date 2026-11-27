import LeanQueueingTheory.Queue.VacationBoundary

/-! # Entry and ending intensities by level and phase, including the full buffer -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open Markov BatchAdmission Matrix Stage
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ}

theorem stages (f : Stage → ℝ) :
    (∑ m,f m) = f closing + f vacation + f standby + f setup + f busy := by
  rw [show (Finset.univ : Finset Stage) = {closing,vacation,standby,setup,busy} by decide]
  simp [Finset.sum_insert,add_assoc]

/-- Contribution from a service which left one more customer at its end.
At capacity there is no such higher level. -/
def higher (f : Level K → ℝ) (n : Level K) :=
  if h : n.val+1≤K then f ⟨n.val+1,by omega⟩ else 0

theorem higher_sum (f : Level K → ℝ) (n : Level K) :
    (∑ r, if r.val=n.val+1 then f r else 0)=higher f n := by
  by_cases h : n.val+1≤K
  · let j : Level K := ⟨n.val+1,by omega⟩
    have eq (r : Level K) : r.val=n.val+1 ↔ r=j := ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩
    simp only [eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,higher,dif_pos h]; rfl
  · have ne (r : Level K) : r.val≠n.val+1 := by have := r.isLt; omega
    simp [ne,higher,h]

private theorem push {K : ℕ} (s₀ : Position K) (m : Stage) (s : Position K) (f : Level K → ℝ) :
    (∑ n, if (if n=0 then s₀ else (m,n))=s then f n else 0) =
      (if s₀=s then f 0 else 0) + (if m=s.1 ∧ s.2≠0 then f s.2 else 0) := by
  rcases s with ⟨d,l⟩
  have h (n : Level K) : (if (if n=0 then s₀ else (m,n))=(d,l) then f n else 0) =
      (if n=0 then (if s₀=(d,l) then f n else 0) else 0) +
      (if n=l then (if m=d ∧ n≠0 then f n else 0) else 0) := by
    by_cases z : n=0 <;> by_cases e : n=l <;> simp_all
  simp_rw [h]
  rw [Finset.sum_add_distrib]; simp

private theorem dispatch {k : ℕ} (v : VacationFlow.Policy) (f : Stage → Level (k+1) → ℝ)
    (hs : f standby 0=0) (hu : f setup 0=0) (hb : f busy 0=0) (s : Position (k+1))
    (ok : admissible s) :
    (∑ m, ∑ n, if leave v m n=s then f m n else 0) =
    match s.1 with
    | closing => f busy 1
    | vacation => f closing 0 + (if v=.multiple then f vacation 0 else 0)
    | standby => if v=.single then f vacation 0 else 0
    | setup => f vacation s.2 + f standby s.2
    | busy => f closing s.2 + f setup s.2 + higher (f busy) s.2 := by
  rcases s with ⟨m,l⟩
  have oneval : ((1:Level (k+1)):ℕ)=1 := by simp
  have closeSum : (∑ n, if leave v busy n=(closing,0) then f busy n else 0) = f busy 1 := by
    have term (n : Level (k+1)) : (if leave v busy n=(closing,0) then f busy n else 0) =
        if n=1 then f busy n else 0 := by
      by_cases z : n=0
      · subst n; simp [hb]
      by_cases one : n=1
      · subst n; simp [leave]
      have hn : ¬n.val≤1 := by
        have nz : n.val≠0 := fun h => z (Fin.ext h)
        have no : n.val≠1 := fun h => one (Fin.ext (h.trans oneval.symm))
        omega
      simp [leave,hn,one]
    simp_rw [term]; simp
  have positive (n : Level (k+1)) (hl : l≠0) : leave v busy n=(busy,l) ↔ n.val=l.val+1 := by
    have hpos : 0 < l.val := Fin.pos_iff_ne_zero.mpr hl
    by_cases h : n.val≤1
    · rw [leave,if_pos h]; simp only [Prod.mk.injEq,reduceCtorEq,false_and,false_iff]; omega
    · rw [leave,if_neg h]; simp only [Prod.mk.injEq,true_and]
      constructor
      · intro eq; have e := congrArg Fin.val eq; change n.val-1=l.val at e; omega
      · intro e; apply Fin.ext; change n.val-1=l.val; omega
  have none (d : Stage) (hd : d≠closing) (hb' : d≠busy) (r : Level (k+1)) (a : Level (k+1)) :
      leave v busy r≠(d,a) := by
    simp only [leave]; split <;> intro e <;> first | exact hd (congrArg Prod.fst e).symm | exact hb' (congrArg Prod.fst e).symm
  rw [stages]
  simp only [leave] at closeSum positive none ⊢
  rw [push,push,push,push]
  cases m with
  | closing =>
    change l=0 at ok; subst l
    rw [closeSum]; cases v <;> simp [hs,hu]
  | vacation =>
    change l=0 at ok; subst l
    simp only [if_neg (none vacation (by decide) (by decide) _ _),Finset.sum_const_zero,add_zero]
    cases v <;> simp
  | standby =>
    change l=0 at ok; subst l
    simp only [if_neg (none standby (by decide) (by decide) _ _),Finset.sum_const_zero,add_zero]
    cases v <;> simp
  | setup =>
    simp only [if_neg (none setup (by decide) (by decide) _ _),Finset.sum_const_zero,add_zero]
    change l≠0 at ok; cases v <;> simp [ok]
  | busy =>
    change l≠0 at ok
    simp_rw [positive _ ok,higher_sum]
    cases v <;> simp [ok]

variable {k : ℕ} (A : Input I (k+1)) (p : BatchAdmission.Policy) (v : VacationFlow.Policy) (D : Periods)

theorem entries (w : State (k+1) I → ℝ) (inv : w ᵥ* embedded A p v D = w)
    (s : Position (k+1)) (valid : admissible s) (b : I) :
    let e := fun m n => ending A p D w m n b
    w (s,b) = match s.1 with
    | closing => e busy 1
    | vacation => e closing 0 + (if v=.multiple then e vacation 0 else 0)
    | standby => if v=.single then e vacation 0 else 0
    | setup => e vacation s.2 + e standby s.2
    | busy => e closing s.2 + e setup s.2 + higher (e busy) s.2 := by
  apply (arrival_balance A p v D w inv (s,b)).trans
  exact dispatch v _ (empty_ending A p v D w inv _ (Or.inl rfl) b)
    (empty_ending A p v D w inv _ (Or.inr (Or.inl rfl)) b)
    (empty_ending A p v D w inv _ (Or.inr (Or.inr rfl)) b) s valid

end LeanQueueingTheory.Queue.VacationBoundary

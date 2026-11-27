import LeanQueueingTheory.Markov.FiniteStationaryRow

/-! # The Poisson equation for a finite irreducible background phase -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable (P : Matrix I I ℝ) (nn : ∀ i j,0≤P i j) (rows : ∀ i,∑ j,P i j=1)
  (reach : ∀ i j, Relation.ReflTransGen (fun i j => 0<P i j) i j)
include nn rows reach

omit [DecidableEq I] in
theorem harmonic_constant (u : I → ℝ) (h : P *ᵥ u=u) : ∃ c,∀ i,u i=c := by
  obtain ⟨a,_,ha⟩:=Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have le (i : I) : u i≤u a:=ha i (Finset.mem_univ _)
  have edge {i j : I} (hi : u i=u a) (pos : 0<P i j) : u j=u a := by
    let loss (k : I):=P i k*(u a-u k)
    have eq : ∑ k,loss k=0 := by
      simp only [loss,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,rows,one_mul]
      exact sub_eq_zero.mpr (hi.symm.trans (congrFun h i).symm)
    have v:= (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (nn i k) (sub_nonneg.mpr (le k)))).mp eq j (Finset.mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left pos.ne')).symm
  refine ⟨u a,fun i => ?_⟩
  have path:=reach a i
  induction path with
  | refl => rfl
  | tail _ step ih => exact edge ih step

omit nn rows reach [Nonempty I] in
/-- The additive correction makes the one-step drift identical in every
phase. Its common value is the stationary phase-average drift. -/
theorem corrector_of_harmonic (harmonic : ∀ x : I → ℝ,P *ᵥ x=x → ∃ c,∀ i,x i=c)
    (π d : I → ℝ) (unit : ∑ i,π i=1) (inv : π ᵥ* P=π) :
    ∃ g : I → ℝ,∀ i,d i+(P *ᵥ g) i-g i=π ⬝ᵥ d := by
  let W : Matrix I I ℝ:=fun _ j => π j
  let M:=1-P+W
  have wm (x : I → ℝ) : W *ᵥ x=fun _ => π ⬝ᵥ x := rfl
  have dot_const (t : ℝ) : π ⬝ᵥ (fun _ => t)=t := by simp [dotProduct,←Finset.sum_mul,unit]
  have cancel (x : I → ℝ) : π ⬝ᵥ (P *ᵥ x)=π ⬝ᵥ x := by rw [dotProduct_mulVec,inv]
  have proj (x : I → ℝ) : π ⬝ᵥ (M *ᵥ x)=π ⬝ᵥ x := by
    simp only [M,add_mulVec,sub_mulVec,one_mulVec,wm,dotProduct_add,dotProduct_sub,cancel,sub_self,zero_add,dot_const]
  have ker (x : I → ℝ) (hx : M *ᵥ x=0) : x=0 := by
    have z : π ⬝ᵥ x=0 := by rw [←proj,hx,dotProduct_zero]
    have harm : P *ᵥ x=x := by
      rw [show M=1-P+W from rfl,add_mulVec,sub_mulVec,one_mulVec,wm,z] at hx
      change x-P *ᵥ x+0=0 at hx
      exact (sub_eq_zero.mp (by simpa using hx)).symm
    obtain ⟨c,hc⟩:=harmonic x harm
    have eq : x=fun _ => c:=funext hc
    rw [eq,dot_const] at z
    exact eq.trans (by rw [z]; rfl)
  have um : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp (fun x y h => sub_eq_zero.mp
    (ker (x-y) (by rw [mulVec_sub,h,sub_self])))
  let rhs := d-(fun _ => π ⬝ᵥ d)
  let g := M⁻¹ *ᵥ rhs
  have solve : M *ᵥ g=rhs := by rw [show g=M⁻¹ *ᵥ rhs from rfl,mulVec_mulVec,mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp um),one_mulVec]
  have z : π ⬝ᵥ g=0 := by rw [←proj,solve]; simp [rhs,dotProduct_sub,dot_const]
  rw [show M=1-P+W from rfl,add_mulVec,sub_mulVec,one_mulVec,wm,z] at solve
  refine ⟨g,fun i => ?_⟩
  have v:=congrFun solve i
  change g i-(P *ᵥ g) i+0=d i-π ⬝ᵥ d at v
  linarith

theorem phase_corrector (π d : I → ℝ) (unit : ∑ i,π i=1) (inv : π ᵥ* P=π) :
    ∃ g : I → ℝ,∀ i,d i+(P *ᵥ g) i-g i=π ⬝ᵥ d :=
  corrector_of_harmonic P (harmonic_constant P nn rows reach) π d unit inv

end LeanQueueingTheory.Markov.QuasiBirthDeath

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # Modes of the finite reflecting birth-death path

There are n edges and n+1 sites. Applying the transpose of the weighted
incidence matrix to a Dirichlet sine wave gives the reflecting mode (4.2.71).
The nonzero spectrum and the norms follow without boundary approximations. -/
namespace LeanQueueingTheory.Queue.PathModes
open Matrix Finset Real
open scoped Matrix
variable {n : ℕ}

noncomputable def angle (m : Fin n) : ℝ := ((m.val:ℝ)+1)*π/(n+1)
noncomputable def frequency (q b : ℝ) := 1+q^2-2*q*cos b
noncomputable def wave (b : ℝ) (r : ℕ) := sin ((r:ℝ)*b)
noncomputable def mode (q b : ℝ) (r : ℕ) := wave b r - q * wave b (r+1)

theorem angle_pos (m : Fin n) : 0 < angle m := by unfold angle; positivity

theorem angle_lt_pi (m : Fin n) : angle m < π := by
  rw [angle,div_lt_iff₀ (by positivity : (0:ℝ)<n+1)]
  have h : (m.val:ℝ) < n := by exact_mod_cast m.isLt
  nlinarith [mul_pos (sub_pos.mpr h) pi_pos]

theorem angle_strict : StrictMono (@angle n) := by
  intro i j h
  unfold angle
  gcongr
  exact_mod_cast h

theorem endpoint (m : Fin n) : wave (angle m) (n+1) = 0 := by
  rw [wave,angle,Nat.cast_add_one, show ((n:ℝ)+1) * (((m.val:ℝ)+1)*π/(n+1)) = ((m.val:ℝ)+1)*π by field_simp]
  exact_mod_cast sin_nat_mul_pi (m.val+1)

theorem recurrence (b : ℝ) (r : ℕ) :
    wave b r + wave b (r+2) = 2*cos b * wave b (r+1) := by
  simp only [wave,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [show (r:ℝ)*b = ((r:ℝ)+1)*b-b by ring,
    show ((r:ℝ)+2)*b = ((r:ℝ)+1)*b+b by ring,sin_sub,sin_add]
  ring

theorem dirichlet_norm (m : Fin n) :
    ∑ i : Fin n, wave (angle m) (i.val+1)^2 = ((n:ℝ)+1)/2 := by
  let b := angle m
  have hp : sin b ≠ 0 := (sin_pos_of_pos_of_lt_pi (angle_pos m) (angle_lt_pi m)).ne'
  have hh := sin_mul_sum_cos (n+1) (2*b) 0
  have hnb : sin (((n+1 : ℕ):ℝ)*(2*b)/2) = 0 := by
    convert endpoint m using 1
    unfold wave b
    ring_nf
  rw [hnb,zero_mul,show 2*b/2=b by ring] at hh
  have hc := (mul_eq_zero.mp hh).resolve_left hp
  have h (i : ℕ) : cos (2*b*i+0) = 1-2*wave b i^2 := by
    rw [add_zero,show 2*b*i=2*((i:ℝ)*b) by ring,cos_two_mul']
    unfold wave
    nlinarith [sin_sq_add_cos_sq ((i:ℝ)*b)]
  simp_rw [h] at hc
  rw [sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul, mul_one,
    sum_range_succ',show wave b 0=0 by simp [wave],zero_pow (by decide : 2≠0),add_zero] at hc
  rw [Fin.sum_univ_eq_sum_range (fun i => wave (angle m) (i+1)^2)]
  change ∑ i ∈ range n, wave b (i+1)^2 = _
  push_cast at hc
  linarith

noncomputable def incidence (q : ℝ) : Matrix (Fin n) (Fin (n+1)) ℝ :=
  fun i r => (if i.succ = r then 1 else 0) - (if i.castSucc = r then q else 0)

theorem incidence_apply (q : ℝ) (v : Fin (n+1) → ℝ) (i : Fin n) :
    (incidence q *ᵥ v) i = v i.succ - q*v i.castSucc := by
  simp [mulVec,dotProduct,incidence,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem transpose_wave (q : ℝ) (m : Fin n) :
    (incidence (n := n) q)ᵀ *ᵥ (fun i => wave (angle m) (i.val+1)) = fun r => mode q (angle m) r.val := by
  ext r
  let b := angle m
  have a : (∑ i : Fin n, (if i.succ = r then (1:ℝ) else 0)*wave b (i.val+1)) = wave b r.val := by
    have hh := Fin.sum_univ_succ (fun j : Fin (n+1) => if j=r then wave b j.val else 0)
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true, Fin.val_zero,show wave b 0=0 by simp [wave],
      ite_self,zero_add, Fin.val_succ] at hh
    simpa [ite_mul] using hh.symm
  have c : (∑ i : Fin n, (if i.castSucc = r then q else 0)*wave b (i.val+1)) = q*wave b (r.val+1) := by
    have hh := Fin.sum_univ_castSucc (fun j : Fin (n+1) => if j=r then q*wave b (j.val+1) else 0)
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Fin.val_last,show wave b (n+1)=0 from endpoint m,
      mul_zero,ite_self,add_zero,Fin.val_castSucc] at hh
    simpa [ite_mul] using hh.symm
  change ∑ i : Fin n, ((_ - _):ℝ) * wave b (i.val+1) = _
  simp only [sub_mul,Finset.sum_sub_distrib,a,c,mode,b]

theorem difference_mode (q : ℝ) (b : ℝ) :
    incidence (n := n) q *ᵥ (fun r => mode q b r.val) =
      fun i => frequency q b * wave b (i.val+1) := by
  ext i
  rw [incidence_apply]
  simp only [Fin.val_succ,Fin.val_castSucc,mode,frequency]
  nlinarith [congrArg (q * ·) (recurrence b i.val)]

theorem difference_ground (q : ℝ) :
    incidence (n := n) q *ᵥ (fun r => q^r.val) = 0 := by
  ext i
  simp [incidence_apply,pow_succ,mul_comm]

end LeanQueueingTheory.Queue.PathModes

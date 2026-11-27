import LeanQueueingTheory.Queue.ReflectingQueue
import Mathlib.Algebra.Field.GeomSum

/-! # Spectral transition probabilities for M/M/1 with finite capacity -/
namespace LeanQueueingTheory.Queue.PathModes
open Matrix Finset NormedSpace MeasureTheory LeanQueueingTheory.Markov
open scoped Matrix NNReal
variable {n : ℕ}

private noncomputable def rightModes (q : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun r m => column q m r / q^r.val
private noncomputable def leftModes (q : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun m r => column q m r * q^r.val / mass q m

private theorem inverse_modes {q : ℝ} (hq : 0 < q) :
    leftModes (n := n) q * rightModes q = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have h (r : Fin (n+1)) : leftModes q i r * rightModes q r j =
      column q i r * column q j r / mass q i := by
    unfold leftModes rightModes
    field_simp
  simp_rw [h]
  rw [← Finset.sum_div]
  change (column q i ⬝ᵥ column q j) / mass q i = _
  by_cases he : i=j
  · subst j
    rw [column_norm,div_self (mass_pos hq i).ne',one_apply_eq]
  · rw [orthogonal hq he,zero_div,one_apply_ne he]

private theorem spectral_action {q : ℝ} (hq : 0 < q) (μ : ℝ) :
    rates (n := n) q μ * rightModes q = rightModes q * diagonal (fun m => -μ * energy q m) := by
  ext i m
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  have h (r : Fin (n+1)) : rates q μ i r * rightModes q r m =
      (-μ/q^i.val) * (stiffness q i r * column q m r) := by
    unfold rates rightModes
    field_simp
  simp_rw [h]
  rw [← Finset.mul_sum]
  change -μ / q^i.val * (stiffness q *ᵥ column q m) i = _
  rw [eigen]
  simp only [Pi.smul_apply,smul_eq_mul,rightModes]
  ring

private theorem exponential {q : ℝ} (hq : 0 < q) (μ t : ℝ) :
    exp (t • rates (n := n) q μ) =
      rightModes q * diagonal (fun m => Real.exp (-t*μ*energy q m)) * leftModes q := by
  let V : (Matrix (Fin (n+1)) (Fin (n+1)) ℝ)ˣ :=
    ⟨rightModes q,leftModes q,mul_eq_one_comm.mp (inverse_modes hq),inverse_modes hq⟩
  have hh : rates (n := n) q μ = (↑V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) * diagonal (fun m => -μ*energy q m) * (↑V⁻¹ : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) := by
    change _ = rightModes q * _ * leftModes q
    rw [← spectral_action hq, Matrix.mul_assoc,mul_eq_one_comm.mp (inverse_modes hq),mul_one]
  rw [hh,← smul_mul_assoc,← Matrix.mul_smul,← diagonal_smul,Matrix.exp_units_conj,Matrix.exp_diagonal]
  congr 2
  apply congrArg diagonal
  funext m
  simp [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,←Real.exp_eq_exp_ℝ,mul_assoc]

/-- The probability of a transition from j to r in time t, with arrivals of
rate μ q² and departures of rate μ whenever the corresponding move fits.
The formula includes time zero, empty and full initial or terminal states,
and the critical load q=1 through the finite normalization sum. -/
theorem transition_spectral {q μ : ℝ} (hq : 0 < q) (hμ : 0 ≤ μ)
    (t : ℝ≥0) (j r : Fin (n+1)) :
    let C := generator (n := n) hq hμ
    (Uniformization.transition C.kernel C.rate t j).real {r} =
      (q^r.val)^2 / (∑ k : Fin (n+1), (q^k.val)^2) +
      (2/((n:ℝ)+1))*(q^r.val/q^j.val) *
        ∑ m : Fin n, mode q (angle m) j.val * mode q (angle m) r.val /
          frequency q (angle m) * Real.exp (-(t:ℝ)*μ*frequency q (angle m)) := by
  intro C
  rw [C.transition_eq]
  change exp ((t:ℝ) • rates q μ) j r = _
  rw [exponential hq,Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [Matrix.mul_diagonal,rightModes,leftModes,column,mass,energy,
    Fin.cases_zero,Fin.cases_succ,mul_zero,Real.exp_zero,mul_one]
  rw [div_self (pow_ne_zero _ hq.ne'),one_mul,← sq,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hf := (frequency_pos hq m).ne'
  field_simp

/-- The constant mode in (4.2.69) has the normalized truncated geometric
mass. The finite sum above also defines the uniform mass at load one. -/
theorem equilibrium_mode {q : ℝ} (h : q^2 ≠ 1) (r : Fin (n+1)) :
    (q^r.val)^2 / (∑ k : Fin (n+1), (q^k.val)^2) =
      (1-q^2)/(1-(q^2)^(n+1))*(q^2)^r.val := by
  have comm (k : ℕ) : (q^k)^2 = (q^2)^k := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  simp_rw [comm]
  rw [Fin.sum_univ_eq_sum_range (fun k => (q^2)^k),geom_sum_eq h]
  rw [div_div_eq_mul_div,show 1-q^2 = -(q^2-1) by ring,
    show 1-(q^2)^(n+1) = -((q^2)^(n+1)-1) by ring,neg_div_neg_eq]
  ring

open Filter
open scoped Topology

/-- Every initial population converges to the same geometric equilibrium.
Each nonconstant summand has its explicit strictly positive decay rate. -/
theorem transition_limit {q μ : ℝ} (hq : 0 < q) (hμ : 0 < μ) (j r : Fin (n+1)) :
    let C := generator (n := n) hq hμ.le
    Tendsto (fun t : ℝ≥0 => (Uniformization.transition C.kernel C.rate t j).real {r}) atTop
      (𝓝 ((q^r.val)^2 / (∑ k : Fin (n+1), (q^k.val)^2))) := by
  intro C
  have ht : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have he (m : Fin n) : Tendsto (fun t : ℝ≥0 => Real.exp (-(t:ℝ)*μ*frequency q (angle m)))
      atTop (𝓝 0) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (ht.atTop_mul_const (mul_pos hμ (frequency_pos hq m))) using 1
    ext t
    simp [mul_assoc]
  have hs := tendsto_finsetSum (Finset.univ : Finset (Fin n)) (fun m _ =>
    (he m).const_mul (mode q (angle m) j.val * mode q (angle m) r.val / frequency q (angle m)))
  have hc := (hs.const_mul ((2/((n:ℝ)+1))*(q^r.val/q^j.val))).const_add
    ((q^r.val)^2 / (∑ k : Fin (n+1), (q^k.val)^2))
  apply Tendsto.congr (fun t => (transition_spectral hq hμ.le t j r).symm)
  simpa only [mul_zero,sum_const_zero,add_zero] using hc

end LeanQueueingTheory.Queue.PathModes

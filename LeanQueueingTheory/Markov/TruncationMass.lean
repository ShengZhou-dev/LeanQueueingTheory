import LeanQueueingTheory.Markov.CountableEquations

/-! # Quantitative nonexplosion from the rates crossing a finite truncation -/
namespace LeanQueueingTheory.Markov.CountableGenerator
open Matrix MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
set_option backward.isDefEq.respectTransparency false
variable (C : CountableGenerator)

theorem survival_lower (n : ℕ) (d : ℝ) (hd : 0≤d) (escape : ∀ i, -d≤∑ j,C.box n i j)
    (i : Fin n) {t : ℝ} (ht : 0≤t) : 1-d*t ≤ ∑ j,C.finite n t i j := by
  let S := fun u : ℝ => ∑ j,C.finite n u i j
  let D := fun u : ℝ => ∑ j,(C.finite n u*C.box n) i j
  have der (u : ℝ) : HasDerivAt S (D u) u := HasDerivAt.fun_sum fun j _ => (C.finite_derivatives n i j u).2
  have upper {u : ℝ} (hu : 0≤u) : -d≤D u := by
    simp only [D,Matrix.mul_apply]; rw [Finset.sum_comm]
    simp only [←Finset.mul_sum]
    calc
      -d ≤ (∑ k,C.finite n u i k)*(-d) := by
        simpa using mul_le_mul_of_nonpos_right (C.finite_sub n hu i).2 (neg_nonpos.mpr hd)
      _ = _ := Finset.sum_mul ..
      _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (escape k) ((C.finite_sub n hu i).1 k)
  have c (j : Fin n) : Continuous (fun u => C.finite n u i j) := by simpa [realBox] using C.realBox_continuous n i j
  have cont : Continuous D := by
    unfold D; simp only [Matrix.mul_apply]; exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => (c k).mul_const _
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t) (fun u _ => der u) (cont.intervalIntegrable ..)
  have le := intervalIntegral.integral_mono_on (μ := volume) ht (intervalIntegrable_const (c := -d)) (cont.intervalIntegrable 0 t)
    (fun u hu => upper hu.1)
  have z : S 0=1 := by simp [S,finite,Matrix.one_apply]
  rw [eq,z,intervalIntegral.integral_const,sub_zero] at le
  change _≤S t; simp only [smul_eq_mul] at le; linarith

theorem regular_of_escape (d : ℕ → ℝ) (nn : ∀ n,0≤d n) (zero : Tendsto d atTop (𝓝 0))
    (escape : ∀ n (i : Fin (n+1)), -(d n)≤∑ j,C.box (n+1) i j) : C.Regular := by
  intro t i
  refine le_antisymm (C.row_le t.coe_nonneg i) ?_
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (1:ℝ))).sub (zero.mul_const (t:ℝ)))
  simp only [zero_mul,sub_zero,ENNReal.ofReal_one] at h
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop i] with n hn
  let a : Fin (n+1) := ⟨i,by omega⟩
  have e : ∑' j,C.killedEntry (n+1) t i j = ENNReal.ofReal (∑ j,C.finite (n+1) t a j) := by
    simp only [killedEntry,dif_pos (show i<n+1 by omega)]
    rw [tsum_fin (n+1) (fun j => ENNReal.ofReal (C.finite _ t a j)),
      ←ENNReal.ofReal_sum_of_nonneg (fun k _ => (C.finite_sub _ t.coe_nonneg a).1 k)]
  exact (ENNReal.ofReal_le_ofReal (C.survival_lower _ _ (nn n) (escape n) a t.coe_nonneg)).trans
    (e ▸ ENNReal.tsum_le_tsum fun j => le_iSup (fun m => C.killedEntry m t i j) (n+1))

end LeanQueueingTheory.Markov.CountableGenerator

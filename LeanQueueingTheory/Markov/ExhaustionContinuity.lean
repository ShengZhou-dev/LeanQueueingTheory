import LeanQueueingTheory.Markov.RegularTransition
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Continuity of countable minimal transition probabilities in time -/
namespace LeanQueueingTheory.Markov.CountableGenerator
open Matrix NormedSpace MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable (C : CountableGenerator)

noncomputable def realBox (n : ℕ) (t : ℝ) (i j : ℕ) : ℝ :=
  if hi : i<n then if hj : j<n then C.finite n t ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

noncomputable def prob (t : ℝ) (i j : ℕ) := (C.entry t i j).toReal

theorem box_bounds (n : ℕ) {t : ℝ} (ht : 0≤t) (i j : ℕ) : C.realBox n t i j ∈ Icc 0 1 := by
  by_cases hi : i<n <;> by_cases hj : j<n
  · have h := C.finite_sub n ht ⟨i,hi⟩
    rw [realBox,dif_pos hi,dif_pos hj]
    exact ⟨h.1 _,(Finset.single_le_sum (fun k _ => h.1 k) (Finset.mem_univ ⟨j,hj⟩)).trans h.2⟩
  all_goals simp [realBox,hi,hj]

theorem prob_limit {t : ℝ} (ht : 0≤t) (i j : ℕ) :
    Tendsto (fun n => C.realBox n t i j) atTop (𝓝 (C.prob t i j)) := by
  have b : C.entry t i j ≤ 1 := (ENNReal.le_tsum j).trans (C.row_le ht i)
  have e := (ENNReal.continuousAt_toReal (lt_of_le_of_lt b ENNReal.one_lt_top).ne).tendsto.comp
    (tendsto_atTop_iSup (C.increasing ht i j))
  apply e.congr; intro n
  have nn := (C.box_bounds n ht i j).1
  change (C.killedEntry n t i j).toReal = C.realBox n t i j
  have eq : C.killedEntry n t i j = ENNReal.ofReal (C.realBox n t i j) := by
    by_cases hi : i<n <;> by_cases hj : j<n <;> simp [killedEntry,realBox,hi,hj]
  rw [eq,ENNReal.toReal_ofReal nn]

theorem prob_bounds {t : ℝ} (ht : 0≤t) (i j : ℕ) : C.prob t i j ∈ Icc 0 1 :=
  isClosed_Icc.mem_of_tendsto (C.prob_limit ht i j) (.of_forall fun n => C.box_bounds n ht i j)

theorem realBox_continuous (n i j : ℕ) : Continuous (fun t => C.realBox n t i j) := by
  have c : Continuous (fun t : ℝ => exp (t • C.box n)) := continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) (C.box n) t).continuousAt
  by_cases hi : i<n <;> by_cases hj : j<n <;> simp [realBox,hi,hj,finite]
  all_goals first | exact continuous_const | exact c.matrix_elem _ _

theorem row_abs (i : ℕ) : Summable (fun k => |C.Q i k|) := (C.row i).summable.abs

theorem finite_derivatives (n : ℕ) (i j : Fin n) (t : ℝ) :
    HasDerivAt (fun s => C.finite n s i j) ((C.box n*C.finite n t) i j) t ∧
    HasDerivAt (fun s => C.finite n s i j) ((C.finite n t*C.box n) i j) t :=
  ⟨hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_exp_smul_const' (C.box n) t) i) j,
   hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_exp_smul_const (C.box n) t) i) j⟩

theorem box_lipschitz (n : ℕ) (i j : Fin n) :
    LipschitzOnWith (Real.toNNReal (∑' k, |C.Q i k|)) (fun t => C.finite n t i j) (Ici 0) := by
  apply (convex_Ici (0:ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t _ => (C.finite_derivatives n i j t).1.hasDerivWithinAt)
  intro t ht
  have ab (k : Fin n) : |C.finite n t k j|≤1 := by
    have h := C.finite_sub n ht k
    rw [abs_of_nonneg (h.1 _)]
    exact (Finset.single_le_sum (fun l _ => h.1 l) (Finset.mem_univ j)).trans h.2
  change ‖_‖₊ ≤ _
  rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ (tsum_nonneg (fun _ => abs_nonneg _))]
  change |(C.box n*C.finite n t) i j| ≤ _
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ k : Fin n,|C.Q i k| := Finset.sum_le_sum fun k _ => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ab k)
    _ ≤ _ := by rw [Fin.sum_univ_eq_sum_range (fun k => |C.Q i k|)]
                exact (C.row_abs i).sum_le_tsum _ (fun _ _ => abs_nonneg _)

theorem prob_continuous (i j : ℕ) : ContinuousOn (fun t => C.prob t i j) (Ici 0) := by
  apply LipschitzOnWith.continuousOn (K := Real.toNNReal (∑' k, |C.Q i k|))
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  apply le_of_tendsto ((C.prob_limit hs i j).dist (C.prob_limit ht i j))
  filter_upwards [eventually_gt_atTop (max i j)] with n hn
  have hi := (le_max_left i j).trans_lt hn
  have hj := (le_max_right i j).trans_lt hn
  simpa only [realBox,dif_pos hi,dif_pos hj] using
    (C.box_lipschitz n ⟨i,hi⟩ ⟨j,hj⟩).dist_le_mul s hs t ht

end LeanQueueingTheory.Markov.CountableGenerator

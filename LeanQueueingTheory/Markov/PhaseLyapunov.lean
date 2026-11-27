import LeanQueueingTheory.Markov.PhaseIntegral

/-! # Strict weighted drift tests for finite killed generators -/
namespace LeanQueueingTheory.Markov.PhaseType
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem drift_weight (G : Matrix I I ℝ) (row : ∀ i, ∑ j, G i j ≤ 0) (gu : IsUnit G) :
    ∃ w : I → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (G *ᵥ w) i < 0 := by
  obtain ⟨w,q,_,hlt,hw,h⟩ := Substochastic.weight (killed G) (killed_row G row) (killed_unit G gu)
  refine ⟨w,fun i => zero_lt_one.trans_le (hw i),?_⟩
  intro i
  have he := h i
  simp only [killed,add_mulVec,one_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
  have hu := mul_lt_mul_of_pos_right hlt (zero_lt_one.trans_le (hw i))
  have hn : (clock G)⁻¹*(G *ᵥ w) i < 0 := by linarith
  by_contra! hnonneg
  exact hn.not_ge (mul_nonneg (inv_pos.mpr (clock_pos G)).le hnonneg)

/-- The maximum principle at the most negative component of x divided by
a positive test vector. A strict test works also for reducible generators. -/
theorem unit_of_drift (G : Matrix I I ℝ) (off : ∀ i j, i ≠ j → 0 ≤ G i j)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (drift : ∀ i, (G *ᵥ w) i < 0) : IsUnit G := by
  have minimum (x : I → ℝ) (hx : G *ᵥ x ≤ 0) : 0 ≤ x := by
    intro k
    by_contra! hk
    let : Nonempty I := ⟨k⟩
    let ratio := fun i => x i/w i
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ ratio Finset.univ_nonempty
    let m := ratio i
    have neg : m < 0 := (hi k (Finset.mem_univ _)).trans_lt (div_neg_of_neg_of_pos hk (hw k))
    have le (j : I) : m*w j ≤ x j := (le_div_iff₀ (hw j)).mp (hi j (Finset.mem_univ _))
    have eq : m*w i = x i := div_mul_cancel₀ _ (hw _).ne'
    have hd : m*(G *ᵥ w) i ≤ (G *ᵥ x) i := by
      simp only [mulVec,dotProduct,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [mul_left_comm]
      by_cases same : i=j
      · subst j; rw [eq]
      · exact mul_le_mul_of_nonneg_left (le j) (off i j same)
    exact (not_lt_of_ge (hx i)) ((mul_pos_of_neg_of_neg neg (drift i)).trans_le hd)
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v u eq
  apply le_antisymm
  · apply sub_nonneg.mp
    exact minimum (u-v) (by rw [mulVec_sub,eq,sub_self])
  · apply sub_nonneg.mp
    exact minimum (v-u) (by rw [mulVec_sub,eq,sub_self])

end LeanQueueingTheory.Markov.PhaseType

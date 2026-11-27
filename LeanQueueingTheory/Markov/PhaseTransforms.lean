import LeanQueueingTheory.Markov.PhaseLifetime

/-! # Moments, Laplace transforms and convolution of PH lifetimes -/
namespace LeanQueueingTheory.Markov.PhaseType.Representation
open Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (R : Representation I)

noncomputable def transfer (s : ℝ) := (-(shifted R.generator s))⁻¹ *ᵥ R.exitRate

theorem resolves_iff (s : ℝ) (q : I → ℝ) :
    R.Resolves s q ↔ (-(shifted R.generator s)) *ᵥ q = R.exitRate := by
  rw [show -(shifted R.generator s) = s • 1-R.generator by simp [shifted],
    sub_mulVec,smul_mulVec,one_mulVec,funext_iff]
  rfl

theorem transfer_solves {s : ℝ} (hs : 0 ≤ s) : R.Resolves s (R.transfer s) := by
  rw [resolves_iff,transfer,mulVec_mulVec,mul_nonsing_inv _ ((-(shifted R.generator s)).isUnit_iff_isUnit_det.mp
    (R.resolvent_unit hs)),one_mulVec]

theorem unique_transfer {s : ℝ} (hs : 0 ≤ s) {q : I → ℝ} (h : R.Resolves s q) : q = R.transfer s :=
  (Matrix.mulVec_injective_iff_isUnit.mpr (R.resolvent_unit hs))
    (((R.resolves_iff ..).mp h).trans ((R.resolves_iff ..).mp (R.transfer_solves hs)).symm)

theorem lifetime_transform {s : ℝ} (hs : 0 ≤ s) :
    ∫ t, Real.exp (-s*t) ∂R.lifetime = R.transferValue (R.transfer s) := by
  simpa only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,Nat.zero_add,pow_one,pairing_eq,transfer,transferValue,
    dotProduct] using R.discounted_moment hs 0

theorem lifetime_moment (k : ℕ) :
    ∫ t, t^k ∂R.lifetime = (k.factorial:ℝ) *
      ((fun i => (R.initial i:ℝ)) ⬝ᵥ (((-R.generator)⁻¹^k) *ᵥ (fun _ => 1))) := by
  have h := R.discounted_moment (s := 0) le_rfl k
  simp only [neg_zero,zero_mul,Real.exp_zero,mul_one,shifted,zero_smul,sub_zero,pairing_eq] at h
  have he : (-R.generator) *ᵥ (fun _ : I => (1:ℝ)) = R.exitRate := by ext i; simp [mulVec,dotProduct,exitRate]
  rw [← he,mulVec_mulVec,pow_succ,mul_assoc,Matrix.nonsing_inv_mul _
    ((-R.generator).isUnit_iff_isUnit_det.mp R.nonsingular.neg),mul_one] at h
  exact h

theorem integrable_moment (k : ℕ) : Integrable (fun t : ℝ => t^k) R.lifetime := by
  rw [lifetime,integrable_withDensity_iff R.density_continuous.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have hi := (R.pairing R.exitRate).integrable_comp (R.integrable_decay (s := 0) le_rfl k).1
  apply hi.congr
  filter_upwards [R.positive_ae] with t ht
  rw [ENNReal.toReal_ofReal ht]
  simp [weighted,shifted,map_smul,smul_eq_mul,density]

theorem convolution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (S : Representation J) {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (ind : IndepFun X Y P) (lx : HasLaw X R.lifetime P) (ly : HasLaw Y S.lifetime P) :
    HasLaw (fun ω => X ω+Y ω) (concatenate R S).lifetime P := by
  have hm : Measurable (fun w => X w+Y w) := hx.add hy
  let Q := P.map (fun ω => X ω+Y ω)
  let : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hm.aemeasurable
  have support (D : Measure ℝ) {F : Ω → ℝ} (h : HasLaw F D P) (hf : Measurable F)
      (hd : ∀ᵐ z ∂D, 0 ≤ z) : ∀ᵐ ω ∂P, 0 ≤ F ω := by
    rw [← h.map_eq] at hd
    exact (ae_map_iff hf.aemeasurable measurableSet_Ici).mp hd
  have hn : ∀ᵐ z ∂Q, 0 ≤ z := (ae_map_iff hm.aemeasurable measurableSet_Ici).mpr
    ((support _ lx hx R.lifetime_supported).and (support _ ly hy S.lifetime_supported) |>.mono
      (fun _ h => add_nonneg h.1 h.2))
  refine ⟨hm.aemeasurable,Probability.LaplaceUniqueness.ext hn (concatenate R S).lifetime_supported (fun n => ?_)⟩
  rw [integral_map hm.aemeasurable (by fun_prop)]
  simp only [← neg_mul]
  have tr (D : Measure ℝ) {F : Ω → ℝ} (h : HasLaw F D P) :
      (∫ w, Real.exp (-(n:ℝ)*F w) ∂P) = ∫ t, Real.exp (-(n:ℝ)*t) ∂D := h.integral_comp (f := fun t : ℝ => Real.exp (-(n:ℝ)*t)) (by fun_prop)
  rw [sum_transform hx hy ind R S ((tr _ lx).trans (R.lifetime_transform (Nat.cast_nonneg n)))
    ((tr _ ly).trans (S.lifetime_transform (Nat.cast_nonneg n))),
    (concatenate R S).lifetime_transform (Nat.cast_nonneg n)]
  exact congrArg (concatenate R S).transferValue ((concatenate R S).unique_transfer (Nat.cast_nonneg n)
    (concatenate_resolves R S (R.transfer_solves (Nat.cast_nonneg n)) (S.transfer_solves (Nat.cast_nonneg n))))

end LeanQueueingTheory.Markov.PhaseType.Representation

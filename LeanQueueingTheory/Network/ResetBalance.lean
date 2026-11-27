import LeanQueueingTheory.Network.SignalBalance

/-! # Resetting an empty queue to a geometric population -/
namespace LeanQueueingTheory.Network.Signals
open MeasureTheory ProbabilityTheory Set NegativeCustomers
open scoped ENNReal NNReal
variable {I : Type*} [Fintype I] [DecidableEq I] (q : I → MM1.Rates)

/-- Replacing one coordinate by a fresh draw from its marginal preserves
the product measure. All the other coordinates can be observed jointly. -/
theorem resample (i : I) : HasLaw (fun z : (I → ℕ) × ℕ => Function.update z.1 i z.2)
    (law q) ((law q).prod (MM1.distribution (q i))) := by
  classical
  refine ⟨Measurable.of_discrete.aemeasurable,Measure.ext_of_singleton (fun n => ?_)⟩
  let D := fun j => if j=i then (univ : Set ℕ) else {n j}
  have pre : (fun z : (I → ℕ) × ℕ => Function.update z.1 i z.2) ⁻¹' {n} = (univ.pi D) ×ˢ {n i} := by
    ext z
    change Function.update z.1 i z.2 = n ↔ (∀ j ∈ (univ : Set I), z.1 j ∈ D j) ∧ z.2=n i
    constructor
    · intro e
      refine ⟨fun j _ => ?_,by simpa using congrFun e i⟩
      by_cases h : j=i
      · simp [D,h]
      · simpa [D,h,Function.update_of_ne] using congrFun e j
    · rintro ⟨h,eq⟩
      ext j
      by_cases hj : j=i
      · simpa [hj] using eq
      · simpa [D,hj,Function.update_of_ne] using h j (mem_univ j)
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),pre,Measure.prod_prod,law,
    Measure.pi_pi,Measure.pi_singleton,←Finset.prod_erase_mul Finset.univ
      (fun j => MM1.distribution (q j) {n j}) (Finset.mem_univ i)]
  have e : (∏ j, MM1.distribution (q j) (D j)) =
      ∏ j ∈ Finset.univ.erase i, MM1.distribution (q j) {n j} := by
    rw [←Finset.prod_erase_mul Finset.univ (fun j => MM1.distribution (q j) (D j)) (Finset.mem_univ i)]
    simp only [D,ite_true,measure_univ,mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  rw [e]

/-- A stationary reset at an empty node draws even the zero value when it
belongs to the marginal. Its traffic coefficient is rho. -/
theorem reset_balance (i : I) (f : (I → ℕ) → ℝ) (bound : ∀ n, ‖f n‖ ≤ 1) :
    (∫ z : (I → ℕ) × ℕ, f (applyAction z.1 (.reset i z.2)) ∂(law q).prod (MM1.distribution (q i))) -
      (∫ n, f n ∂law q) = (q i).rho*delta q i f := by
  let R := MM1.distribution (q i)
  let g := fun n : I → ℕ => ∫ k, f (Function.update n i k) ∂R
  have ig (n) : Integrable (fun k => f (Function.update n i k)) R :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun k => bound _)
  have upper (n) : ‖g n‖ ≤ 1 := by
    calc
      _ ≤ ∫ k, ‖f (Function.update n i k)‖ ∂R := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℕ, (1:ℝ) ∂R := integral_mono (ig n).norm (integrable_const _) (fun _ => bound _)
      _ = _ := by simp [R]
  have any (F : ((I → ℕ) × ℕ) → I → ℕ) : Integrable (fun z => f (F z)) ((law q).prod R) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun _ => bound _)
  have eg := (resample q i).integral_comp (f := f) Measurable.of_discrete.aestronglyMeasurable
  change (∫ z : (I → ℕ) × ℕ, f (Function.update z.1 i z.2) ∂(law q).prod R) = _ at eg
  rw [integral_prod _ (any _)] at eg
  change (∫ n, g n ∂law q) = ∫ n, f n ∂law q at eg
  have gf (n) : g (addCustomer n i) = g n := by
    dsimp [g,addCustomer]; simp only [Function.update_idem]
  have inner (n : I → ℕ) : (∫ k, f (applyAction n (.reset i k)) ∂R) =
      g n+(occupied i).indicator (fun m => f m-g m) n := by
    by_cases h : n i=0
    · simp [applyAction,h,occupied,g]
    · simp [applyAction,h,occupied,Nat.pos_iff_ne_zero,R]
  have hi : Integrable f (law q) := Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ bound)
  have hg : Integrable g (law q) := Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ upper)
  have ha : Integrable (fun n => f (addCustomer n i)) (law q) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun _ => bound _)
  change (∫ z : (I → ℕ) × ℕ, f (applyAction z.1 (.reset i z.2)) ∂(law q).prod R)-_ = _
  rw [integral_prod _ (any _)]
  simp_rw [inner]
  have iv : Integrable (fun n => f n-g n) (law q) := hi.sub hg
  rw [integral_add hg (iv.indicator (s := occupied i) MeasurableSet.of_discrete),integral_indicator MeasurableSet.of_discrete,
    occupied_integral]
  simp_rw [gf]
  rw [integral_sub ha hg,eg]
  unfold delta
  ring

end LeanQueueingTheory.Network.Signals

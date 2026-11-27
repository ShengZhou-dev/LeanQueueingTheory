import LeanQueueingTheory.ContinuousTime.RenewalMeasure
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # Bounded harmonic functions of independent real increments

For a harmonic function, its mean squared change in one step is bounded by
each successive increment of the second moment along the random walk.
Translation commutes with the walk, so Jensen's inequality gives this bound
at the original point for every step. Boundedness then forces zero change.
-/
namespace LeanQueueingTheory.ContinuousTime.Renewal

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal Topology

private theorem bounded_integral {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsFiniteMeasure m] {g : α → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ a, |g a| ≤ B) :
    Integrable g m :=
  (integrable_const B).mono' hg.aestronglyMeasurable (ae_of_all _ hB)

private theorem bounded_square {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsFiniteMeasure m] {g : α → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ a, |g a| ≤ B) :
    Integrable (fun a => g a ^ 2) m := by
  apply bounded_integral m (hg.pow_const 2) (B := B^2)
  intro a
  rw [← sq_abs (g a), abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB a) 2

private theorem square_mean_le {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsProbabilityMeasure m] {g : α → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ a, |g a| ≤ B) :
    (∫ a, g a ∂m)^2 ≤ ∫ a, g a^2 ∂m := by
  have V := variance_nonneg g m
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    (bounded_square m hg hB))] at V
  exact sub_nonneg.mp V

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}

theorem harmonic_epochs (hf : Continuous f) {B : ℝ} (bound : ∀ x, |f x| ≤ B)
    (harmonic : ∀ x, (∫ y, f (x-y) ∂μ) = f x) (n : ℕ) (x : ℝ) :
    (∫ y, f (x-y) ∂epochWithOrigin μ n) = f x := by
  induction n with
  | zero => simp [epochWithOrigin]
  | succ n ih =>
    rw [epochWithOrigin_succ, integral_conv (f := fun y => f (x-y)) (bounded_integral _
      (hf.measurable.comp (measurable_const.sub measurable_id)) (fun y => bound (x-y)))]
    simpa only [← sub_sub, harmonic] using ih

theorem harmonic_shift_ae (hf : Continuous f) {B : ℝ} (bound : ∀ x, |f x| ≤ B)
    (harmonic : ∀ x, (∫ y, f (x-y) ∂μ) = f x) (x : ℝ) :
    ∀ᵐ y ∂μ, f (x-y) = f x := by
  let d := fun a b : ℝ => f (x-a-b)-f (x-b)
  have bd (a b : ℝ) : |d a b| ≤ B+B := (abs_sub _ _).trans (add_le_add (bound _) (bound _))
  let Q := fun n : ℕ => ∫ b, f (x-b)^2 ∂epochWithOrigin μ n
  let v := ∫ a, d a 0 ^ 2 ∂μ
  have step (n : ℕ) : v ≤ Q (n+1) - Q n := by
    let ν := epochWithOrigin μ n
    have md : Continuous (Function.uncurry d) := by dsimp [Function.uncurry, d]; fun_prop
    have joint : Integrable (Function.uncurry (fun a b => d a b ^ 2)) (μ.prod ν) :=
      bounded_square _ md.measurable (fun z => bd z.1 z.2)
    have mdiff (a : ℝ) : (∫ b, d a b ∂ν) = d a 0 := by
      rw [show (fun b => d a b) = (fun b => f ((x-a)-b)-f (x-b)) from rfl,
        integral_sub (bounded_integral _ (by fun_prop) (fun b => bound (x-a-b)))
          (bounded_integral _ (by fun_prop) (fun b => bound (x-b))),
        harmonic_epochs μ hf bound harmonic, harmonic_epochs μ hf bound harmonic]
      simp [d]
    have J (a : ℝ) : d a 0 ^ 2 ≤ ∫ b, d a b ^ 2 ∂ν := by
      rw [← mdiff]
      exact square_mean_le ν (md.measurable.of_uncurry_left) (bd a)
    have split (b : ℝ) : (∫ a, d a b ^ 2 ∂μ) =
        (∫ a, f (x-b-a)^2 ∂μ)-f (x-b)^2 := by
      let g := fun a : ℝ => f (x-b-a)
      have im := bounded_integral μ (g := g) (by dsimp [g]; fun_prop) (fun a => bound _)
      have i2 := bounded_square μ (g := g) (by dsimp [g]; fun_prop) (fun a => bound _)
      have eq (a : ℝ) : d a b ^ 2 = (g a^2 - (2*f (x-b))*g a) + f (x-b)^2 := by
        simp only [d, g, sub_right_comm x a b]
        ring
      simp_rw [eq]
      rw [integral_add (f := fun a => g a^2-(2*f (x-b))*g a) (i2.sub (im.const_mul _)) (integrable_const _), integral_sub i2 (im.const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      change _ - _ * (∫ a, f (x-b-a) ∂μ) + _ = _
      rw [harmonic]
      ring
    have i2 := bounded_square (ν.prod μ) (g := fun z : ℝ × ℝ => f (x-z.1-z.2))
      (by fun_prop) (fun z => bound _)
    calc
      v ≤ ∫ a, ∫ b, d a b ^ 2 ∂ν ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) joint.integral_prod_left (ae_of_all _ J)
      _ = ∫ b, ∫ a, d a b ^ 2 ∂μ ∂ν := integral_integral_swap joint
      _ = Q (n+1) - Q n := by
        simp_rw [split]
        rw [integral_sub i2.integral_prod_left (bounded_square ν (by fun_prop) (fun b => bound (x-b)))]
        dsimp only [Q]
        rw [epochWithOrigin_succ, integral_conv (bounded_square _ (by fun_prop) (fun b => bound (x-b)))]
        simp only [← sub_sub, ν]
  have sum (n : ℕ) : (n:ℝ)*v ≤ Q n := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul]; exact integral_nonneg fun _ => sq_nonneg _
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul]; linarith [step n]
  have upper (n : ℕ) : Q n ≤ B^2 := by
    calc
      _ ≤ ∫ _ : ℝ, B^2 ∂epochWithOrigin μ n :=
        integral_mono (bounded_square _ (by fun_prop) (fun b => bound (x-b))) (integrable_const _)
          fun b => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bound (x-b)) 2
      _ = _ := by simp
  have zero : v = 0 := by
    apply le_antisymm _ (integral_nonneg fun _ => sq_nonneg _)
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_gt (B^2/v)
    exact (not_lt_of_ge ((sum n).trans (upper n))) ((div_lt_iff₀ h).mp hn)
  have eq := (integral_eq_zero_iff_of_nonneg (fun a => sq_nonneg (d a 0))
    (bounded_square μ (by dsimp [d]; fun_prop) (fun a => bd a 0))).mp zero
  filter_upwards [eq] with a ha
  change d a 0^2 = 0 at ha
  have hz : d a 0 = 0 := by nlinarith
  simpa [d, sub_eq_zero] using hz

/-- The closed additive subgroup generated by the support consists of periods
of every bounded continuous harmonic function of the random walk. -/
theorem harmonic_periods (hf : Continuous f) {B : ℝ} (bound : ∀ x, |f x| ≤ B)
    (harmonic : ∀ x, (∫ y, f (x-y) ∂μ) = f x) {a : ℝ}
    (ha : a ∈ (AddSubgroup.closure μ.support).topologicalClosure) (x : ℝ) : f (x-a) = f x := by
  let H : AddSubgroup ℝ := {
    carrier := {a | ∀ x, f (x-a) = f x}
    zero_mem' := by simp
    add_mem' := by intro a b ha hb x; rw [← sub_sub, hb, ha]
    neg_mem' := by intro a ha x; simpa using (ha (x+a)).symm }
  have hs : μ.support ⊆ (H : Set ℝ) := by
    intro a ha x
    exact Measure.support_subset_of_isClosed
      (isClosed_eq (hf.comp (continuous_const.sub continuous_id)) continuous_const)
      (harmonic_shift_ae μ hf bound harmonic x) ha
  have hc : IsClosed (H : Set ℝ) := by
    change IsClosed {a | ∀ x, f (x-a) = f x}
    rw [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (hf.comp (continuous_const.sub continuous_id)) continuous_const
  exact (AddSubgroup.topologicalClosure_minimal _ ((AddSubgroup.closure_le H).mpr hs) hc ha) x

end LeanQueueingTheory.ContinuousTime.Renewal

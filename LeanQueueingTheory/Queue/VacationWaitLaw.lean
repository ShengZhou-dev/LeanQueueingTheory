import LeanQueueingTheory.Markov.ResidualDurationLaw
import LeanQueueingTheory.Queue.VacationCalendar
import LeanQueueingTheory.Queue.ThresholdWaiting

/-! # The delay from the mode observed by an admitted batch -/
namespace LeanQueueingTheory.Queue.VacationBoundary
open MeasureTheory ProbabilityTheory Matrix Set Markov ConservativeGenerator BatchAdmission Stage
open scoped ENNReal NNReal MeasureTheory
set_option backward.isDefEq.respectTransparency false

theorem measurable_discount (θ : ℝ) : Measurable (discountValue θ) := by unfold discountValue; fun_prop

theorem laplace_dirac (x : ℝ≥0) (θ : ℝ) : laplace (Measure.dirac x) θ=discountValue θ x := by
  rw [laplace,lintegral_dirac' _ (measurable_discount θ)]

theorem laplace_smul (a : ℝ≥0∞) (ν : Measure ℝ≥0) (θ : ℝ) : laplace (a • ν) θ=a*laplace ν θ := by
  simp [laplace,lintegral_smul_measure]

theorem laplace_sum {J : Type*} [Fintype J] (ν : J → Measure ℝ≥0) (θ : ℝ) :
    laplace (∑ j,ν j) θ=∑ j,laplace (ν j) θ := by simp [laplace,lintegral_finsetSum_measure]

theorem laplace_conv (A B : Measure ℝ≥0) [SFinite A] [SFinite B] (θ : ℝ) :
    laplace (A ∗ B) θ=laplace A θ*laplace B θ := by
  rw [laplace,Measure.conv,lintegral_map (measurable_discount θ) (by fun_prop)]
  have e (x y : ℝ≥0) : discountValue θ (x+y)=discountValue θ x*discountValue θ y := by
    simp [discountValue,mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [e]
  exact lintegral_prod_mul (measurable_discount θ).aemeasurable (measurable_discount θ).aemeasurable

theorem finite_laplace (ν : Measure ℝ≥0) [IsFiniteMeasure ν] {θ : ℝ} (hθ : 0≤θ) :
    laplace ν θ=ENNReal.ofReal (StationaryWorkload.lst ν θ) := by
  symm; apply ofReal_integral_eq_lintegral_ofReal
  · apply Integrable.of_bound (by fun_prop) 1
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) x.coe_nonneg
  · exact ae_of_all _ fun _ => (Real.exp_pos _).le

noncomputable def positiveDuration (D : PeriodLaw) := D.law.map Real.toNNReal

instance (D : PeriodLaw) : IsProbabilityMeasure (positiveDuration D) :=
  Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable Real.toNNReal D.law)

theorem duration_laplace (D : PeriodLaw) {θ : ℝ} (hθ : 0≤θ) :
    laplace (positiveDuration D) θ=ENNReal.ofReal (durationTransform D θ) := by
  rw [finite_laplace _ hθ,StationaryWorkload.lst,positiveDuration,integral_map (by fun_prop) (by fun_prop)]
  congr 1; apply integral_congr_ae
  exact D.supported.mono fun t ht => by simp [Real.coe_toNNReal _ ht]

theorem services_laplace (B : Measure ℝ≥0) [IsProbabilityMeasure B] (n : ℕ) {θ : ℝ} (hθ : 0≤θ) :
    laplace (Probability.RandomCountSum.sums B n) θ=(laplace B θ)^n := by
  rw [finite_laplace _ hθ,BatchDurations.fixed_lst,finite_laplace _ hθ,ENNReal.ofReal_pow]
  exact integral_nonneg (fun _ => (Real.exp_pos _).le)

/-- A residual service already accounts for the customer currently in service. -/
def ahead (m : Stage) (n : ℕ) := if m=busy then n-1 else n

def needsSetup (m : Stage) := m=standby ∨ m=vacation

instance (m : Stage) : Decidable (needsSetup m) := by unfold needsSetup; infer_instance

/-- R is the calendar occupation measure of the residual time at this state.
During closing or standby the effective residual is zero. The tagged label
counts its predecessors in the same arriving batch, starting at zero. -/
noncomputable def waitFrom (D : Periods) (m : Stage) (n label : ℕ) (R : Measure ℝ≥0) :=
  (R ∗ (if needsSetup m then positiveDuration D.setup else Measure.dirac 0)) ∗
    Probability.RandomCountSum.sums (positiveDuration D.service) (ahead m n+label)

theorem wait_from_transform (D : Periods) (m : Stage) (n l : ℕ) (R : Measure ℝ≥0)
    [IsFiniteMeasure R] {θ : ℝ} (hθ : 0≤θ) :
    laplace (waitFrom D m n l R) θ=laplace R θ *
      (if needsSetup m then ENNReal.ofReal (durationTransform D.setup θ) else 1) *
      ENNReal.ofReal (durationTransform D.service θ)^(ahead m n+l) := by
  unfold waitFrom
  split <;> rw [laplace_conv,laplace_conv,services_laplace _ _ hθ,duration_laplace _ hθ]
  · rw [duration_laplace _ hθ]
  · simp [laplace_dirac,discountValue]

end LeanQueueingTheory.Queue.VacationBoundary

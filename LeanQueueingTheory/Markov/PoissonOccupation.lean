import LeanQueueingTheory.Markov.UniformizedKernel
import LeanQueueingTheory.Probability.MixedPoisson

/-! # Expected time at proposal states during an independent random duration

For each proposal index m the Poisson tail at t equals the clock rate
times the integral of its m-count probability from zero to t. Tonelli
then converts the actual calendar occupation of a uniformized path into
a sum of step laws weighted by the chance of reaching the next tick.
-/
namespace LeanQueueingTheory.Markov.Uniformization
open MeasureTheory ProbabilityTheory Set Probability
open scoped NNReal ENNReal
variable (g : ℝ≥0)

private noncomputable def density (n : ℕ) (u : ℝ) :=
  Real.exp (-((g:ℝ)*u))*((g:ℝ)*u)^n/n.factorial

theorem clock_occupation (n : ℕ) (t : ℝ≥0) :
    (g:ℝ≥0∞)*(∫⁻ u : ℝ in Ioc 0 (t:ℝ),Poisson.countLaw g u.toNNReal {n})=Poisson.countLaw g t (Ioi n) := by
  have der (u : ℝ) : HasDerivAt (fun x : ℝ => -Erlang.tail n ((g:ℝ)*x)) ((g:ℝ)*density g n u) u := by
    convert! ((Erlang.tail_deriv n ((g:ℝ)*u)).comp u ((hasDerivAt_id u).const_mul (g:ℝ))).neg using 1
    unfold density; ring
  have zero : Erlang.tail n 0=1 := by rw [Erlang.tail,Finset.sum_range_succ' _ n]; simp
  have fc : Continuous (density g n) := by unfold density; fun_prop
  have integ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (t:ℝ)) (fun u _ => der u)
    ((continuous_const.mul fc).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le t.coe_nonneg,mul_zero,zero] at integ
  have atom (u : ℝ) (hu : 0≤u) : Poisson.countLaw g u.toNNReal {n}=ENNReal.ofReal (density g n u) := by
    rw [←ofReal_measureReal,Poisson.countLaw_singleton]; simp [density,Real.coe_toNNReal _ hu]
  have ae := (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := (t:ℝ)))).mono
    (fun u hu => atom u hu.1.le)
  rw [lintegral_congr_ae ae,←ofReal_integral_eq_lintegral_ofReal (fc.intervalIntegrable 0 t).1
    ((ae_restrict_mem measurableSet_Ioc).mono (fun u hu => show 0≤density g n u by unfold density; have := hu.1.le; positivity)),
    ←ENNReal.ofReal_coe_nnreal (p := g),←ENNReal.ofReal_mul g.coe_nonneg,integ,←ofReal_measureReal (μ := Poisson.countLaw g t),
    show Ioi n=(Iic n)ᶜ from (compl_Iic).symm,probReal_compl_eq_one_sub measurableSet_Iic,Poisson.countLaw_Iic]
  congr 1; ring

variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] (K : Kernel E E)
  (x : E) (D : Set E)

private theorem clock_atom_meas (n : ℕ) : Measurable (fun u : ℝ => Poisson.countLaw g u.toNNReal {n}) :=
  ((Randomization.arrivals g).measurable_coe (measurableSet_singleton n)).comp (by fun_prop)

theorem occupation_steps (t : ℝ≥0) :
    (g:ℝ≥0∞)*(∫⁻ u : ℝ in Ioc 0 (t:ℝ),transition K g u.toNNReal x D)=
      ∑' m : ℕ,Poisson.countLaw g t (Ioi m)*(K^m) x D := by
  have series (u : ℝ) : transition K g u.toNNReal x D=∑' m : ℕ,Poisson.countLaw g u.toNNReal {m}*(K^m) x D := by
    change Measure.sum _ D=_; rw [Measure.sum_apply _ (.of_discrete : MeasurableSet D)]; rfl
  simp only [series,lintegral_tsum (fun m => ((clock_atom_meas g m).mul_const _).aemeasurable),
    lintegral_mul_const _ (clock_atom_meas g _),←ENNReal.tsum_mul_left,←mul_assoc,clock_occupation]

theorem measurable_transition : Measurable (fun u : ℝ => transition K g u.toNNReal x D) := by
  have series (u : ℝ) : transition K g u.toNNReal x D=∑' m : ℕ,Poisson.countLaw g u.toNNReal {m}*(K^m) x D := by
    change Measure.sum _ D=_; rw [Measure.sum_apply _ (.of_discrete : MeasurableSet D)]; rfl
  simp_rw [series]; exact Measurable.tsum fun m => (clock_atom_meas g m).mul_const _

/-- The left side integrates the actual transition probability at every
calendar time up to the independent renewal. -/
theorem random_occupation (A : Measure ℝ≥0) :
    (g:ℝ≥0∞)*(∫⁻ t : ℝ≥0,∫⁻ u : ℝ in Ioc 0 (t:ℝ),transition K g u.toNNReal x D ∂volume ∂A)=
      ∑' m : ℕ,(Randomization.arrivals g ∘ₘ A) (Ioi m)*(K^m) x D := by
  have interval : Measurable (fun t : ℝ≥0 => ∫⁻ u : ℝ in Ioc 0 (t:ℝ),transition K g u.toNNReal x D) := by
    apply Monotone.measurable
    intro a b le; exact lintegral_mono_set (Ioc_subset_Ioc_right le)
  rw [←lintegral_const_mul _ interval]
  simp_rw [occupation_steps]
  let F (m : ℕ) (t : ℝ≥0) := Poisson.countLaw g t (Ioi m)
  have mt (m) : Measurable (F m) := (Randomization.arrivals g).measurable_coe measurableSet_Ioi
  change (∫⁻ t,∑' m,F m t*(K^m) x D ∂A)=_
  rw [lintegral_tsum (fun m => ((mt m).mul_const _).aemeasurable)]
  apply tsum_congr; intro m
  rw [lintegral_mul_const _ (mt m),Randomization.event _ _ measurableSet_Ioi]; rfl

end LeanQueueingTheory.Markov.Uniformization

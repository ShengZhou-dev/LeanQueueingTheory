import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Pollaczek–Khinchine formulas for the stationary FCFS workload

Work drains at unit speed away from zero. A Poisson arrival of rate r
adds an independent service requirement of law B. The stationary workload
law satisfies the weak stationary generator equation for smooth tests with
integrable drift and jumps. Both the service law and the law of the
pre-arrival workload are probability measures on nonnegative reals.
-/
namespace LeanQueueingTheory.Queue.StationaryWorkload
open MeasureTheory Real Set
open scoped NNReal

noncomputable def lst (ν : Measure ℝ≥0) (t : ℝ) := ∫ x, exp (-t*(x : ℝ)) ∂ν
noncomputable def mean (ν : Measure ℝ≥0) := ∫ x : ℝ≥0, (x : ℝ) ∂ν

/-- Weak stationarity for the workload generator. Jumps are tested on the
independent product of the workload and service laws. -/
def Stationary (W B : Measure ℝ≥0) (r : ℝ) : Prop :=
  ∀ F f : ℝ → ℝ, (∀ x, 0 ≤ x → HasDerivAt F (f x) x) →
    Integrable (fun w : ℝ≥0 => if w=0 then 0 else f w) W →
    Integrable (fun z : ℝ≥0 × ℝ≥0 => F (z.1 + (z.2 : ℝ)) - F z.1) (W.prod B) →
    (∫ w : ℝ≥0, if w=0 then 0 else f w ∂W) =
      r * ∫ z : ℝ≥0 × ℝ≥0, F (z.1 + (z.2 : ℝ)) - F z.1 ∂W.prod B

private theorem bounded_exp (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : ℝ≥0 => exp (-t*(x : ℝ))) ν := by
  apply Integrable.of_bound (by fun_prop) 1
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) x.coe_nonneg)

variable (W B : Measure ℝ≥0) [IsProbabilityMeasure W] [IsProbabilityMeasure B] {r : ℝ}

theorem idle (h : Stationary W B r) (hs : Integrable (fun x : ℝ≥0 => (x : ℝ)) B) :
    W.real {0} = 1 - r*mean B := by
  have X : (fun w : ℝ≥0 => if w=0 then (0:ℝ) else 1) =
      ({0}ᶜ : Set ℝ≥0).indicator (fun _ => (1:ℝ)) := by ext w; by_cases hw : w=0 <;> simp [hw,indicator]
  have hh := h id (fun _ => 1) (fun x _ => hasDerivAt_id x)
    (X ▸ ((integrable_const _).indicator (measurableSet_singleton _).compl))
    (by simpa using (hs.comp_snd (μ := W)))
  rw [X,integral_indicator_const _ (measurableSet_singleton _).compl] at hh
  simp only [smul_eq_mul,mul_one,probReal_compl_eq_one_sub (measurableSet_singleton _),
    id_eq,add_sub_cancel_left,integral_fun_snd,probReal_univ] at hh
  dsimp [mean]
  linarith

/-- The stationary transform balance holds before division, including the
normalization point t=0. -/
theorem transform_balance (h : Stationary W B r) {t : ℝ} (ht : 0 ≤ t) :
    lst W t * (t-r+r*lst B t) = t * W.real {0} := by
  let f := fun x : ℝ => exp (-t*x)
  have hW := bounded_exp W ht
  have hB := bounded_exp B ht
  have factor (z : ℝ≥0 × ℝ≥0) : f (z.1 + (z.2 : ℝ)) - f z.1 = f z.1 * f z.2 - f z.1 := by
    simp [f,mul_add,Real.exp_add,mul_comm]
  have cut : (fun w : ℝ≥0 => if w=0 then (0:ℝ) else -t*f w) =
      fun w : ℝ≥0 => -t * (f w - ({0} : Set ℝ≥0).indicator (fun _ => (1:ℝ)) w) := by
    ext w; by_cases hw : w=0 <;> simp [hw,f,indicator]
  have meas0 : MeasurableSet ({0} : Set ℝ≥0) := measurableSet_singleton _
  have hInd : Integrable (({0} : Set ℝ≥0).indicator (fun _ => (1:ℝ))) W :=
    (integrable_const _).indicator meas0
  have hProd : Integrable (fun z : ℝ≥0 × ℝ≥0 => f z.1 * f z.2) (W.prod B) := hW.mul_prod hB
  have somega := h f (fun x => -t*f x) (fun x _ => by
      simpa [f,mul_comm] using (((hasDerivAt_id x).const_mul (-t)).exp))
    (cut ▸ ((hW.sub hInd).const_mul (-t))) (by simp only [factor]; exact hProd.sub (hW.comp_fst B))
  rw [cut,integral_const_mul,integral_sub hW hInd,integral_indicator_const _ meas0] at somega
  simp only [factor,smul_eq_mul,mul_one] at somega
  have hFirst : Integrable (fun z : ℝ≥0 × ℝ≥0 => f z.1) (W.prod B) := hW.comp_fst B
  rw [integral_sub hProd hFirst,
    integral_prod_mul (fun x : ℝ≥0 => f x) (fun x : ℝ≥0 => f x),
    integral_fun_fst (fun x : ℝ≥0 => f x),probReal_univ,one_smul] at somega
  change -t * (lst W t - W.real {0}) = r * (lst W t * lst B t - lst W t) at somega
  linarith

/-- Stability makes the transform denominator positive at every t>0. -/
theorem transform (h : Stationary W B r) (hr : 0 ≤ r) {t : ℝ} (ht : 0 < t)
    (hs : Integrable (fun x : ℝ≥0 => (x : ℝ)) B) (stable : r*mean B < 1) :
    lst W t = t*(1-r*mean B)/(t-r+r*lst B t) := by
  have lower : 1-t*mean B ≤ lst B t := by
    have h' := integral_mono ((integrable_const 1).sub (hs.const_mul t)) (bounded_exp B ht.le)
      (fun x => by
        change 1-t*(x:ℝ) ≤ exp (-t*x)
        linarith [add_one_le_exp (-t*(x:ℝ))])
    change (∫ x : ℝ≥0, 1-t*(x:ℝ) ∂B) ≤ _ at h'
    rw [integral_sub (integrable_const _) (hs.const_mul t),integral_const_mul] at h'
    simpa [mean,lst] using h'
  have den : 0 < t-r+r*lst B t := by
    nlinarith [mul_nonneg hr (sub_nonneg.mpr lower),mul_pos ht (sub_pos.mpr stable)]
  apply (eq_div_iff den.ne').mpr
  rw [← idle W B h hs]
  exact transform_balance W B h ht.le

/-- The quadratic test gives the mean waiting time, with integrability of
the workload and a finite second service moment. No second workload moment
is needed because the generator uses the jump difference. -/
theorem waiting_mean (h : Stationary W B r) (hw : Integrable (fun w : ℝ≥0 => (w : ℝ)) W)
    (hs : Integrable (fun s : ℝ≥0 => (s : ℝ)) B)
    (hs2 : Integrable (fun s : ℝ≥0 => (s : ℝ)^2) B) (stable : r*mean B < 1) :
    mean W = r * (∫ s : ℝ≥0, (s : ℝ)^2 ∂B) / (2*(1-r*mean B)) := by
  have cut : (fun w : ℝ≥0 => if w=0 then (0:ℝ) else 2*(w:ℝ)) = fun w : ℝ≥0 => 2*(w:ℝ) := by
    ext w; split_ifs with h <;> simp [*]
  have jump (z : ℝ≥0 × ℝ≥0) : ((z.1:ℝ)+z.2)^2-(z.1:ℝ)^2 =
      2*((z.1:ℝ)*z.2) + (z.2:ℝ)^2 := by ring
  have hp := hw.mul_prod hs
  have hi : Integrable (fun z : ℝ≥0 × ℝ≥0 => 2*((z.1:ℝ)*z.2)) (W.prod B) := hp.const_mul _
  have hh := h (fun x => x^2) (fun x => 2*x) (fun x _ => by simpa using (hasDerivAt_pow 2 x))
    (cut ▸ hw.const_mul 2) (by simp only [jump]; exact hi.add (hs2.comp_snd W))
  simp only [cut,jump,integral_add hi (hs2.comp_snd W),integral_const_mul,integral_prod_mul] at hh
  rw [integral_fun_snd (fun s : ℝ≥0 => (s:ℝ)^2),probReal_univ,one_smul] at hh
  apply (eq_div_iff (mul_pos (by norm_num) (sub_pos.mpr stable)).ne').mpr
  dsimp [mean] at *
  linarith

/-- A finite second service moment and subcritical load suffice for a finite
mean workload. The truncated derivative grows to w; no workload moment is
assumed when testing stationarity. -/
theorem workload_integrable (h : Stationary W B r) (hr : 0 ≤ r)
    (hs : Integrable (fun s : ℝ≥0 => (s : ℝ)) B)
    (hs2 : Integrable (fun s : ℝ≥0 => (s : ℝ)^2) B) (stable : r*mean B < 1) :
    Integrable (fun w : ℝ≥0 => (w : ℝ)) W := by
  let q (n : ℕ) (w : ℝ) := min w (n:ℝ)
  let bound := r * (∫ s : ℝ≥0, (s:ℝ)^2 ∂B) / (1-r*mean B)
  have continuousQ (n : ℕ) : Continuous (q n) := continuous_id.min continuous_const
  have hi (n : ℕ) : Integrable (fun w : ℝ≥0 => q n w) W := by
    apply Integrable.of_bound ((continuousQ n).comp NNReal.continuous_coe).aestronglyMeasurable n
    exact ae_of_all _ fun w => by
      change ‖min (w:ℝ) (n:ℝ)‖ ≤ n
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min w.coe_nonneg (Nat.cast_nonneg _))]
      exact min_le_right _ _
  have hb (n : ℕ) : (∫ w : ℝ≥0, q n w ∂W) ≤ bound := by
    let F := fun x : ℝ => ∫ u in (0:ℝ)..x, q n u
    have der (x : ℝ) : HasDerivAt F (q n x) x := intervalIntegral.integral_hasDerivAt_right
      ((continuousQ n).intervalIntegrable _ _) (continuousQ n).aestronglyMeasurable.stronglyMeasurableAtFilter
      (continuousQ n).continuousAt
    have cont : Continuous F := continuous_iff_continuousAt.mpr fun x => (der x).continuousAt
    let jump := fun z : ℝ≥0 × ℝ≥0 => F (z.1+(z.2:ℝ)) - F z.1
    let upper := fun z : ℝ≥0 × ℝ≥0 => q n z.1 * (z.2:ℝ) + (z.2:ℝ)^2
    have ih : Integrable upper (W.prod B) := ((hi n).mul_prod hs).add (hs2.comp_snd W)
    have bounds (z : ℝ≥0 × ℝ≥0) : 0 ≤ jump z ∧ jump z ≤ upper z := by
      obtain ⟨w,s⟩ := z
      have hle : (w:ℝ) ≤ w+(s:ℝ) := le_add_of_nonneg_right s.coe_nonneg
      have eq : jump (w,s) = ∫ u in (w:ℝ)..w+(s:ℝ), q n u :=
        sub_eq_iff_eq_add.mpr (by
          dsimp [jump,F]
          rw [add_comm (∫ u in (w:ℝ)..w+(s:ℝ), q n u) (∫ u in (0:ℝ)..w, q n u),intervalIntegral.integral_add_adjacent_intervals
            ((continuousQ n).intervalIntegrable _ _) ((continuousQ n).intervalIntegrable _ _)])
      rw [eq]
      refine ⟨intervalIntegral.integral_nonneg hle (fun u hu => le_min (w.coe_nonneg.trans hu.1)
        (Nat.cast_nonneg _)), ?_⟩
      calc
        _ ≤ ∫ _u in (w:ℝ)..w+(s:ℝ), q n w + (s:ℝ) :=
          intervalIntegral.integral_mono_on hle ((continuousQ n).intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) (fun u hu => by
              change min u (n:ℝ) ≤ min (w:ℝ) n + s
              rcases le_total (w:ℝ) n with hn | hn
              · rw [min_eq_left hn]; exact (min_le_left _ _).trans hu.2
              · rw [min_eq_right hn]; exact (min_le_right _ _).trans (le_add_of_nonneg_right s.coe_nonneg))
        _ = upper (w,s) := by simp [upper,intervalIntegral.integral_const,smul_eq_mul]; ring
    have ij : Integrable jump (W.prod B) := ih.mono' (by dsimp [jump]; fun_prop)
      (ae_of_all _ fun z => (Real.norm_of_nonneg (bounds z).1).le.trans (bounds z).2)
    have cut : (fun w : ℝ≥0 => if w=0 then 0 else q n w) = fun w : ℝ≥0 => q n w := by
      ext w; by_cases he : w=0 <;> simp [he,q]
    have eq := h F (q n) (fun x _ => der x) (cut ▸ hi n) ij
    rw [cut] at eq
    have hh := mul_le_mul_of_nonneg_left (integral_mono ij ih fun z => (bounds z).2) hr
    change (∫ w : ℝ≥0, q n w ∂W) = r * ∫ z, jump z ∂W.prod B at eq
    rw [←eq] at hh
    dsimp only [upper] at hh
    rw [integral_add ((hi n).mul_prod hs) (hs2.comp_snd W),integral_prod_mul (fun w : ℝ≥0 => q n w) (fun s : ℝ≥0 => (s:ℝ)),
      integral_fun_snd (fun s : ℝ≥0 => (s:ℝ)^2),probReal_univ,one_smul] at hh
    apply (le_div_iff₀ (sub_pos.mpr stable)).mpr
    dsimp [mean]
    linarith only [hh]
  refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w : ℝ≥0 => w.coe_nonneg)).mpr ?_⟩
  have repr (w : ℝ≥0) : ENNReal.ofReal (w:ℝ) = ⨆ n : ℕ, ENNReal.ofReal (q n w) := by
    apply le_antisymm
    · obtain ⟨n,hn⟩ := exists_nat_ge (w:ℝ)
      exact (le_iSup (fun n => ENNReal.ofReal (q n w)) n).trans_eq' (by simp [q,hn])
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  simp_rw [repr]
  rw [lintegral_iSup (f := fun n (w : ℝ≥0) => ENNReal.ofReal (q n w)) (fun n => ((continuousQ n).comp NNReal.continuous_coe).measurable.ennreal_ofReal)
    (fun a b hab w => ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hab)))]
  apply lt_of_le_of_lt (b := ENNReal.ofReal bound) _ ENNReal.ofReal_lt_top
  apply iSup_le
  intro n
  rw [←ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ fun w => le_min w.coe_nonneg (Nat.cast_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (hb n)

theorem pk_mean (h : Stationary W B r) (hr : 0 ≤ r) (hs : Integrable (fun s : ℝ≥0 => (s : ℝ)) B)
    (hs2 : Integrable (fun s : ℝ≥0 => (s : ℝ)^2) B) (stable : r*mean B < 1) :
    mean W = r * (∫ s : ℝ≥0, (s : ℝ)^2 ∂B) / (2*(1-r*mean B)) :=
  waiting_mean W B h (workload_integrable W B h hr hs hs2 stable) hs hs2 stable

end LeanQueueingTheory.Queue.StationaryWorkload

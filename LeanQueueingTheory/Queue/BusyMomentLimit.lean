import LeanQueueingTheory.Queue.BusyMomentRecursion

/-! # Removing the hitting-time truncation without an optional-stopping assumption -/
namespace LeanQueueingTheory.MM1.Busy
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

noncomputable def raw (r : Rates) (i k : ℕ) := ∫ w, (hit i w:ℝ)^k ∂inputs r

theorem actual_limit (r : Rates) (i k : ℕ) (c : ℝ) (hb : ∀ n, moment r n i k ≤ c) :
    Integrable (fun w => (hit i w:ℝ)^k) (inputs r) ∧
    Tendsto (fun n => moment r n i k) atTop (𝓝 (raw r i k)) := by
  let F := fun n w => (cut n i w:ℝ)^k
  let H := fun w => (hit i w:ℝ)^k
  have hf : ∀ n, Integrable (F n) (inputs r) := fun n => integrable_cut r n i k
  have lim : ∀ᵐ w ∂inputs r, Tendsto (fun n => F n w) atTop (𝓝 (H w)) := by
    filter_upwards [eventually_empty r i] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (hit i w)] with n hn
    simp [F,H,cut_eq_min n i hw,min_eq_right hn]
  have mono : ∀ᵐ w ∂inputs r, Monotone fun n => F n w := by
    filter_upwards [eventually_empty r i] with w hw a b hab
    dsimp [F]
    simp only [cut_eq_min _ i hw]
    exact_mod_cast Nat.pow_le_pow_left (min_le_min_right _ hab) k
  have le : ∫⁻ w, ‖H w‖ₑ ∂inputs r ≤ ENNReal.ofReal c := by
    have ht := lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hf n).aemeasurable.ennreal_ofReal)
      (by filter_upwards [mono] with w hw a b h using ENNReal.ofReal_le_ofReal (hw h))
      (by filter_upwards [lim] with w hw using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hw)
    have hn (w) : ‖H w‖ₑ = ENNReal.ofReal (H w) := Real.enorm_of_nonneg (by dsimp [H]; positivity)
    simp_rw [hn]
    apply le_of_tendsto' ht
    intro n
    rw [←ofReal_integral_eq_lintegral_ofReal (hf n) (ae_of_all _ fun w => by dsimp [F]; positivity)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hH : Integrable H (inputs r) :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hf n).1) lim,le.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hH,integral_tendsto_of_tendsto_of_monotone hf hH mono lim⟩

theorem first_limit (r : Rates) (i : ℕ) :
    Integrable (fun w => (hit i w:ℝ)^1) (inputs r) ∧
    Tendsto (fun n => moment r n i 1) atTop (𝓝 (raw r i 1)) :=
  actual_limit r i 1 (first r i) (fun n => (bounded r n i).1)
theorem second_limit (r : Rates) (i : ℕ) :
    Integrable (fun w => (hit i w:ℝ)^2) (inputs r) ∧
    Tendsto (fun n => moment r n i 2) atTop (𝓝 (raw r i 2)) :=
  actual_limit r i 2 (second r i) (fun n => (bounded r n i).2)

theorem average_limit (r : Rates) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 (g j))) (i : ℕ) :
    Tendsto (fun n => average r (f n) i) atTop (𝓝 (average r g i)) :=
  ((h _).const_mul _).add ((h _).const_mul _)

theorem actual_first (r : Rates) (i : ℕ) :
    raw r (i+1) 1 = 1+average r (fun j => raw r j 1) i := by
  have h := (first_limit r (i+1)).2.comp (tendsto_add_atTop_nat 1)
  have h' := (average_limit r _ _ (fun j => (first_limit r j).2) i).const_add 1
  apply tendsto_nhds_unique h
  exact h'.congr (fun n => (first_recur r n i).symm)

theorem actual_second (r : Rates) (i : ℕ) :
    raw r (i+1) 2 = 1+2*average r (fun j => raw r j 1) i+average r (fun j => raw r j 2) i := by
  have h := (second_limit r (i+1)).2.comp (tendsto_add_atTop_nat 1)
  have a := average_limit r _ _ (fun j => (first_limit r j).2) i
  have b := average_limit r _ _ (fun j => (second_limit r j).2) i
  apply tendsto_nhds_unique h
  exact (((a.const_mul 2).const_add 1).add b).congr (fun n => (second_recur r n i).symm)

end LeanQueueingTheory.MM1.Busy

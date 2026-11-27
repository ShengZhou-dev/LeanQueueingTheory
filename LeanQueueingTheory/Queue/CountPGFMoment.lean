import LeanQueueingTheory.Queue.VacationPopulation

/-! # Recovering a finite mean from a left derivative of a count PGF

Finite truncations of the geometric sum are dominated by the full PGF
difference quotient. A finite limit therefore proves integrability before
the first moment is evaluated. -/
namespace LeanQueueingTheory.Queue.VacationEmbedded
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology ENNReal

theorem finite_mean_of_slope (C : Measure ℕ) [IsProbabilityMeasure C] {m : ℝ}
    (limit : Tendsto (fun z => (1-G C z)/(1-z)) (𝓝[<] 1) (𝓝 m)) :
    Integrable (fun n : ℕ => (n:ℝ)) C ∧ (∫ n : ℕ, (n:ℝ) ∂C) = m := by
  have rangeZ : ∀ᶠ z : ℝ in 𝓝[<] 1, z ∈ Set.Ico 0 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1)),
      self_mem_nhdsWithin (s := Iio (1:ℝ))] with z ha hb
    exact ⟨ha.le,hb⟩
  let q := fun (K n : ℕ) => ((min n K:ℕ):ℝ)
  have hint (K : ℕ) : Integrable (q K) C := Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    K (ae_of_all _ fun n => by change ‖((min n K:ℕ):ℝ)‖ ≤ (K:ℝ); rw [Real.norm_natCast]; exact_mod_cast min_le_right n K)
  have approx (K : ℕ) : (∫ n, q K n ∂C) ≤ m := by
    let f := fun (z : ℝ) (n : ℕ) => ∑ j ∈ range (min n K), z^j
    have bound {z : ℝ} (hz : z ∈ Set.Ico 0 1) (n : ℕ) : ‖f z n‖ ≤ q K n := by
      rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun j _ => pow_nonneg hz.1 j)]
      simpa [q] using sum_le_sum (s := range (min n K)) (fun j _ => pow_le_one₀ hz.1 hz.2.le (n := j))
    have seq (n : ℕ) : Tendsto (fun z => f z n) (𝓝[<] 1) (𝓝 (q K n)) := by
      have p (j : ℕ) : Tendsto (fun z : ℝ => z^j) (𝓝[<] 1) (𝓝 1) := by
        simpa only [id_eq,one_pow] using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)).pow j
      simpa [f,q] using tendsto_finsetSum (range (min n K)) (fun j _ => p j)
    have ll := tendsto_integral_filter_of_dominated_convergence (μ := C) (F := f) (q K)
      (.of_forall fun _ => Measurable.of_discrete.aestronglyMeasurable)
      (rangeZ.mono fun z hz => ae_of_all _ (bound hz)) (hint K) (ae_of_all _ seq)
    apply le_of_tendsto_of_tendsto ll limit
    filter_upwards [rangeZ] with z hz
    have pos := sub_pos.mpr hz.2
    apply (le_div_iff₀ pos).mpr
    rw [←integral_mul_const]
    have eq (n : ℕ) : f z n*(1-z) = 1-z^(min n K) := geom_sum_mul_neg z _
    simp_rw [eq]
    have hj := integral_power C (Measurable.of_discrete (f := fun n => min n K)) ⟨hz.1,hz.2.le⟩
    rw [integral_sub (integrable_const 1) hj]
    simp only [integral_const,probReal_univ,one_smul,G,sub_le_sub_iff_left]
    exact integral_mono (integral_power C measurable_id ⟨hz.1,hz.2.le⟩) hj
      (fun n => pow_le_pow_of_le_one hz.1 hz.2.le (min_le_left n K))
  have hi : Integrable (fun n : ℕ => (n:ℝ)) C := by
    apply (lintegral_ofReal_ne_top_iff_integrable Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun n => Nat.cast_nonneg n)).mp
    have e (n : ℕ) : ENNReal.ofReal (n:ℝ) = ⨆ K, ENNReal.ofReal (q K n) := by
      apply le_antisymm
      · exact (le_iSup (fun K => ENNReal.ofReal (q K n)) n).trans_eq' (by simp [q])
      · exact iSup_le fun K => ENNReal.ofReal_le_ofReal (by dsimp [q]; exact_mod_cast min_le_left n K)
    simp_rw [e]
    rw [lintegral_iSup (f := fun K n => ENNReal.ofReal (q K n)) (fun K => Measurable.of_discrete)
      (fun a b hab n => ENNReal.ofReal_le_ofReal (by dsimp [q]; exact_mod_cast min_le_min_left n hab))]
    apply ne_of_lt
    apply lt_of_le_of_lt (b := ENNReal.ofReal m) _ ENNReal.ofReal_lt_top
    apply iSup_le
    intro K
    rw [←ofReal_integral_eq_lintegral_ofReal (hint K) (ae_of_all _ fun n => Nat.cast_nonneg (min n K))]
    exact ENNReal.ofReal_le_ofReal (approx K)
  exact ⟨hi,tendsto_nhds_unique (mean_slope C hi) limit⟩

end LeanQueueingTheory.Queue.VacationEmbedded

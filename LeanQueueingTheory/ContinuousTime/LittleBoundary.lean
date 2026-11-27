import LeanQueueingTheory.ContinuousTime.Little

/-! # Little's law from two observed limits

When full sojourn accumulated per unit time tends to a finite limit, its increase
in a sliding unit interval is sublinear. Thus every customer who arrived by a
fixed fraction of the horizon has already departed, eventually. This removes
the separate boundary assumption, even with simultaneous arrivals and unbounded
sojourns.
-/
namespace LeanQueueingTheory.ContinuousTime.SamplePath
open Filter Topology

private theorem sojourn_le_unit_increment (q : SamplePath) (i : ℕ) :
    q.sojourn i ≤ q.totalSojourn (q.arrival i) - q.totalSojourn (q.arrival i - 1) := by
  classical
  let a := q.arrival i
  have hsub : q.arrived (a - 1) ⊆ q.arrived a := q.arrived_mono (by linarith)
  have hi : i ∈ q.arrived a \ q.arrived (a - 1) :=
    Finset.mem_sdiff.mpr ⟨(q.mem_arrived _ _).mpr le_rfl,
      fun h => (by linarith [((q.mem_arrived _ _).mp h : a ≤ a - 1)] : False)⟩
  have h := Finset.single_le_sum (f := q.sojourn)
    (fun n _ => sub_nonneg.mpr (q.arrival_le_departure n)) hi
  change q.sojourn i ≤ (∑ n ∈ q.arrived a, _) - ∑ n ∈ q.arrived (a-1), _
  linarith [Finset.sum_sdiff hsub (f := q.sojourn)]

private theorem unit_increment_sublinear (q : SamplePath) {c : ℝ}
    (h : Tendsto (fun t => q.totalSojourn t / t) atTop (𝓝 c)) :
    Tendsto (fun t => (q.totalSojourn t - q.totalSojourn (t-1)) / t) atTop (𝓝 0) := by
  have hshift : Tendsto (fun t : ℝ => t - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have hone : Tendsto (fun t : ℝ => 1 - 1 / t) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_id.const_div_atTop (1 : ℝ))
  have hlim := h.sub ((h.comp hshift).mul hone)
  rw [mul_one, sub_self] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  dsimp
  field_simp [show t ≠ 0 by linarith, show t - 1 ≠ 0 by linarith]

/-- Uniformly over arrivals up to a growing horizon, the latest departure is
at most a factor `1 + ε` beyond that horizon, for each positive `ε`. -/
theorem eventually_departed_by (q : SamplePath) {c : ℝ}
    (h : Tendsto (fun t => q.totalSojourn t / t) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ i ∈ q.arrived t, q.departure i ≤ (1 + ε) * t := by
  have he := (q.unit_increment_sublinear h).eventually_lt_const hε
  obtain ⟨a, ha⟩ := eventually_atTop.mp he
  let A := max a 1
  let B := ∑ j ∈ q.arrived A, q.departure j
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop (0 : ℝ)] with t hB ht i hi
  have hit := (q.mem_arrived _ _).mp hi
  by_cases hA : q.arrival i ≤ A
  · have hib : q.departure i ≤ B := Finset.single_le_sum (f := q.departure)
      (fun j _ => (q.arrival_nonneg j).trans (q.arrival_le_departure j)) ((q.mem_arrived A i).mpr hA)
    linarith [mul_nonneg hε.le ht]
  · have hia : a ≤ q.arrival i := (le_max_left a 1).trans (le_of_lt (lt_of_not_ge hA))
    have hip : 0 < q.arrival i := lt_of_lt_of_le zero_lt_one
      ((le_max_right a 1).trans (le_of_lt (lt_of_not_ge hA)))
    have hw := (div_lt_iff₀ hip).mp (ha _ hia)
    have hs := q.sojourn_le_unit_increment i
    unfold sojourn at hs
    linarith [mul_le_mul_of_nonneg_left hit hε.le]

private theorem early_cohort_area (q : SamplePath) {c b : ℝ}
    (h : Tendsto (fun t => q.totalSojourn t / t) atTop (𝓝 c)) (hb : 0 < b) (hb' : b < 1) :
    ∀ᶠ t in atTop, q.totalSojourn (b*t) ≤ q.area t := by
  have he : 0 < 1/b - 1 := by rw [sub_pos, lt_div_iff₀ hb]; simpa using hb'
  have hd := (tendsto_id.const_mul_atTop hb).eventually (q.eventually_departed_by h he)
  filter_upwards [hd, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  have hsub := q.arrived_mono (show b*t ≤ t by nlinarith)
  rw [area_eq_sum_clipped]
  calc
    q.totalSojourn (b*t) = ∑ i ∈ q.arrived (b*t), clippedTime (q.arrival i) (q.departure i) t := by
      apply Finset.sum_congr rfl
      intro i hi
      have hd' := ht i hi
      have hdt : q.departure i ≤ t := by
        convert hd' using 1
        dsimp
        field_simp
        ring
      simp [sojourn, clippedTime, min_eq_right hdt, max_eq_right (q.arrival_nonneg i),
        max_eq_left (sub_nonneg.mpr (q.arrival_le_departure i))]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_right _ _)

/-- The population time average and accumulated full sojourn per unit time have
the same limit. There is no separate boundary, queue length or discipline condition. -/
theorem area_limit_of_total_sojourn (q : SamplePath) {c : ℝ}
    (h : Tendsto (fun t => q.totalSojourn t / t) atTop (𝓝 c)) :
    Tendsto (fun t => q.area t / t) atTop (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have hex : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ l < b*c := by
      by_cases hc : 0 < c
      · have hm : max 0 (l/c) < 1 := max_lt zero_lt_one ((div_lt_iff₀ hc).mpr (by simpa using hl))
        obtain ⟨b, hlow, hhigh⟩ := exists_between hm
        exact ⟨b, (le_max_left _ _).trans_lt hlow, hhigh,
          (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hlow)⟩
      · exact ⟨1/2, by norm_num, by norm_num, by linarith⟩
    obtain ⟨b, hb, hb', hbl⟩ := hex
    have hbt := (h.comp (tendsto_id.const_mul_atTop hb)).const_mul b
    have hlow : ∀ᶠ t in atTop, l < b * (q.totalSojourn (b*t)/(b*t)) := hbt (Ioi_mem_nhds hbl)
    filter_upwards [hlow, q.early_cohort_area h hb hb',
      eventually_gt_atTop (0 : ℝ)] with t ht hle ht0
    have heq : b * (q.totalSojourn (b*t)/(b*t)) = q.totalSojourn (b*t)/t := by
      field_simp [ne_of_gt hb, ne_of_gt ht0]
    exact lt_of_lt_of_le (heq ▸ ht) (div_le_div_of_nonneg_right hle ht0.le)
  · intro u hu
    filter_upwards [h.eventually_lt_const hu, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by
      linarith [q.area_add_residual t, q.residual_nonneg t]) ht0) ht

/-- Textbook Little's law for time and customer averages. -/
theorem little_of_rate_and_mean (q : SamplePath) {rate mean : ℝ}
    (hRate : Tendsto q.arrivalRate atTop (𝓝 rate))
    (hMean : Tendsto q.meanSojourn atTop (𝓝 mean)) :
    Tendsto (fun t => q.area t / t) atTop (𝓝 (rate*mean)) := by
  apply q.area_limit_of_total_sojourn
  apply (hRate.mul hMean).congr
  intro t
  have ha := q.area_add_residual t
  have hav := q.average_identity t
  rw [← ha, add_div]
  linarith

/-- With chronological labels, the arrived cohort is the initial segment of
customer labels, including every customer in a simultaneous batch. -/
theorem arrived_eq_range (q : SamplePath) (hord : Monotone q.arrival) (t : ℝ) :
    q.arrived t = Finset.range (q.arrived t).card := by
  apply Finset.eq_of_subset_of_card_le _ (by simp)
  intro i hi
  apply Finset.mem_range.mpr
  have hsub : Finset.range (i+1) ⊆ q.arrived t := by
    intro j hj
    exact (q.mem_arrived _ _).mpr ((hord (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans
      ((q.mem_arrived _ _).mp hi))
  simpa using Finset.card_le_card hsub

theorem arrival_count_atTop (q : SamplePath) : Tendsto (fun t => (q.arrived t).card) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (∑ j ∈ Finset.range n, q.arrival j)] with t ht
  have hsub : Finset.range n ⊆ q.arrived t := by
    intro j hj
    apply (q.mem_arrived _ _).mpr
    exact (Finset.single_le_sum (fun i _ => q.arrival_nonneg i) hj).trans ht
  simpa using Finset.card_le_card hsub

/-- The customer average is taken along natural-number indices as in (3.2.2).
Its limit and the arrival rate imply the continuous-time population limit (3.2.3). -/
theorem little_of_customer_averages (q : SamplePath) (hord : Monotone q.arrival) {rate mean : ℝ}
    (hRate : Tendsto q.arrivalRate atTop (𝓝 rate))
    (hMean : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, q.sojourn i) / n) atTop (𝓝 mean)) :
    Tendsto (fun t => q.area t / t) atTop (𝓝 (rate*mean)) := by
  apply q.little_of_rate_and_mean hRate ((hMean.comp q.arrival_count_atTop).congr _)
  intro t
  change (∑ i ∈ Finset.range (q.arrived t).card, q.sojourn i) / _ = (∑ i ∈ q.arrived t, q.sojourn i) / _
  rw [← q.arrived_eq_range hord t]

/-- Finitely many customers present at the observation origin may have arbitrary
finite remaining lifetimes. Their occupied time has zero long-run contribution. -/
theorem little_with_initial_customers {ι : Type*} (q : SamplePath) (initial : Finset ι)
    (remaining : ι → ℝ) {rate mean : ℝ} (hRate : Tendsto q.arrivalRate atTop (𝓝 rate))
    (hMean : Tendsto q.meanSojourn atTop (𝓝 mean)) :
    Tendsto (fun t => (q.area t + ∫ u in Set.Ico 0 t,
      cohortPopulation initial (fun _ => 0) remaining u) / t) atTop (𝓝 (rate*mean)) := by
  have hz : Tendsto (fun t => (∑ i ∈ initial, clippedTime 0 (remaining i) t) / t) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun t : ℝ => (∑ i ∈ initial, max (remaining i) 0)/t)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact div_nonneg (Finset.sum_nonneg (fun _ _ => le_max_right _ _)) ht
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      apply div_le_div_of_nonneg_right _ ht
      apply Finset.sum_le_sum
      intro i _
      simp only [clippedTime, max_self, sub_zero, max_le_iff]
      exact ⟨(min_le_right t (remaining i)).trans (le_max_left _ 0), le_max_right _ _⟩
    · exact tendsto_id.const_div_atTop (∑ i ∈ initial, max (remaining i) 0)
  simp_rw [integral_cohortPopulation, add_div]
  simpa only [add_zero] using (q.little_of_rate_and_mean hRate hMean).add hz

end LeanQueueingTheory.ContinuousTime.SamplePath

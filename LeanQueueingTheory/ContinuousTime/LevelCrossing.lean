import LeanQueueingTheory.ContinuousTime.Epochs
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.HasLaw

/-! # Arrival-before and departure-after state probabilities
A finite window can contain a random number of transitions. Its two endpoint
occupancies may be dependent and need only have the same marginal law.
-/
namespace LeanQueueingTheory.ContinuousTime.LevelCrossing
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

def up (x : ℕ → ℕ) (n i : ℕ) := ∑ j ∈ Finset.range n,
  if x j = i ∧ x (j+1) = i+1 then 1 else 0

def down (x : ℕ → ℕ) (n i : ℕ) := ∑ j ∈ Finset.range n,
  if x j = i+1 ∧ x (j+1) = i then 1 else 0

def above (i y : ℕ) : ℕ := if i < y then 1 else 0

/-- Pathwise balance including both boundary terms; idle steps are allowed. -/
theorem window_balance (x : ℕ → ℕ) (n i : ℕ)
    (hs : ∀ j < n, x (j+1) ≤ x j + 1 ∧ x j ≤ x (j+1) + 1) :
    up x n i + above i (x 0) = down x n i + above i (x n) := by
  induction n with
  | zero => simp [up, down]
  | succ n ih =>
    have h := ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))
    have hn := hs n (Nat.lt_succ_self n)
    unfold up down at h ⊢
    simp only [Finset.sum_range_succ]
    unfold above at h ⊢
    split_ifs at * <;> omega

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem integral_above {Y : Ω → ℕ} (hY : Measurable Y) (i : ℕ) :
    ∫⁻ ω, (above i (Y ω) : ℝ≥0∞) ∂P = P (Y ⁻¹' Ioi i) := by
  have he (ω : Ω) : (above i (Y ω) : ℝ≥0∞) =
      (Y ⁻¹' Ioi i).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    by_cases h : i < Y ω <;> simp [above, h, Set.indicator, Set.mem_preimage]
  simp_rw [he]
  rw [lintegral_indicator (hY measurableSet_Ioi)]
  simp

/-- Equality of state-specific expected event counts under equal endpoint laws.
No moment of the queue length is required. -/
theorem expected_crossings (x : Ω → ℕ → ℕ) (k : Ω → ℕ)
    (hs : ∀ ω j, j < k ω → x ω (j+1) ≤ x ω j + 1 ∧ x ω j ≤ x ω (j+1) + 1)
    {μ : Measure ℕ} (hm₀ : Measurable (fun ω => x ω 0)) (hm₁ : Measurable (fun ω => x ω (k ω)))
    (h₀ : HasLaw (fun ω => x ω 0) μ P) (h₁ : HasLaw (fun ω => x ω (k ω)) μ P) (i : ℕ) :
    (∫⁻ ω, (up (x ω) (k ω) i : ℝ≥0∞) ∂P) = ∫⁻ ω, (down (x ω) (k ω) i : ℝ≥0∞) ∂P := by
  have hab : Measurable (fun y : ℕ => (above i y : ℝ≥0∞)) := Measurable.of_discrete
  have h := lintegral_congr (μ := P) (fun ω => congrArg (Nat.cast : ℕ → ℝ≥0∞)
    (window_balance (x ω) (k ω) i (hs ω)))
  simp only [Nat.cast_add] at h
  have ha : Measurable (fun ω => (above i (x ω 0) : ℝ≥0∞)) := hab.comp hm₀
  have hb : Measurable (fun ω => (above i (x ω (k ω)) : ℝ≥0∞)) := hab.comp hm₁
  rw [lintegral_add_right _ ha, lintegral_add_right _ hb] at h
  have hstart := integral_above (P := P) hm₀ i
  have hend := integral_above (P := P) hm₁ i
  rw [hstart, hend] at h
  have he : P ((fun ω => x ω 0) ⁻¹' Ioi i) = P ((fun ω => x ω (k ω)) ⁻¹' Ioi i) :=
    (h₀.measure_eq (p := fun y => y ∈ Ioi i) measurableSet_Ioi).trans
      (h₁.measure_eq (p := fun y => y ∈ Ioi i) measurableSet_Ioi).symm
  rw [he] at h
  exact (ENNReal.add_left_inj (measure_ne_top _ _)).mp h

/-- Normalize the intensity at each level by the intensity of all such events.
Under a finite positive total, these ratios are the state probabilities sampled
by a typical arrival or departure in the window. -/
theorem state_probabilities (x : Ω → ℕ → ℕ) (k : Ω → ℕ)
    (hs : ∀ ω j, j < k ω → x ω (j+1) ≤ x ω j + 1 ∧ x ω j ≤ x ω (j+1) + 1)
    {μ : Measure ℕ} (hm₀ : Measurable (fun ω => x ω 0)) (hm₁ : Measurable (fun ω => x ω (k ω)))
    (h₀ : HasLaw (fun ω => x ω 0) μ P) (h₁ : HasLaw (fun ω => x ω (k ω)) μ P)
    (i : ℕ) :
    let U := fun j => ∫⁻ ω, (up (x ω) (k ω) j : ℝ≥0∞) ∂P
    let D := fun j => ∫⁻ ω, (down (x ω) (k ω) j : ℝ≥0∞) ∂P
    U i / (∑' j, U j) = D i / (∑' j, D j) := by
  dsimp only
  simp_rw [expected_crossings x k hs hm₀ hm₁ h₀ h₁]


noncomputable def beforeArrival (m : ℕ) (a d : Epochs) (j : ℕ) :=
  m + j - d.count (a.time j)

noncomputable def afterDeparture (m : ℕ) (a d : Epochs) (k : ℕ) :=
  m + a.count (d.time k) - (k + 1)

/-- Indexed finite-sample identity for cumulative state probabilities.
The offset depends on the tested level and the initial population. -/
theorem indexed_cdf (m i k : ℕ) (hk : m ≤ k + 1 + i) (a d : Epochs)
    (ht : ∀ j n, a.time j ≠ d.time n) :
    afterDeparture m a d k ≤ i ↔ beforeArrival m a d (k + 1 + i - m) ≤ i := by
  let j := k + 1 + i - m
  have hcross : a.count (d.time k) ≤ j ↔ k < d.count (a.time j) := by
    rw [a.count_le, show (k < d.count (a.time j)) ↔ ¬ d.count (a.time j) ≤ k from not_le.symm, d.count_le]
    exact ⟨fun h => not_lt_of_ge h.le, fun h => lt_of_le_of_ne (le_of_not_gt h) (ht j k).symm⟩
  change m + a.count (d.time k) - (k+1) ≤ i ↔ m + j - d.count (a.time j) ≤ i
  dsimp [j] at *
  omega

omit [IsProbabilityMeasure P] in
open Filter in
/-- At each level, any limits of the indexed arrival and departure CDFs coincide.
An initial population m is fixed as in the textbook's indexed proof. -/
theorem indexed_cdf_limits (m i : ℕ) (a d : Ω → Epochs)
    (ht : ∀ ω j n, (a ω).time j ≠ (d ω).time n) {u v : ℝ}
    (hA : Tendsto (fun j => P.real {ω | beforeArrival m (a ω) (d ω) j ≤ i}) atTop (𝓝 u))
    (hD : Tendsto (fun k => P.real {ω | afterDeparture m (a ω) (d ω) k ≤ i}) atTop (𝓝 v)) :
    u = v := by
  have hj : Tendsto (fun k : ℕ => k + 1 + i - m) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    exact ⟨b+m, fun k hk => by omega⟩
  apply tendsto_nhds_unique _ hD
  apply (hA.comp hj).congr'
  filter_upwards [eventually_ge_atTop m] with k hk
  apply congrArg P.real
  ext ω
  exact (indexed_cdf m i k (by omega) (a ω) (d ω) (ht ω)).symm

omit [IsProbabilityMeasure P] in
open Filter in
/-- The limiting arrival-before and departure-after laws coincide, so in
particular they have equal probability at every individual queue length. -/
theorem indexed_state_laws (m : ℕ) (a d : Ω → Epochs)
    (ht : ∀ ω j n, (a ω).time j ≠ (d ω).time n)
    (A D : Measure ℕ) [IsProbabilityMeasure A] [IsProbabilityMeasure D]
    (hA : ∀ i, Tendsto (fun j => P.real {ω | beforeArrival m (a ω) (d ω) j ≤ i})
      atTop (𝓝 (A.real (Iic i))))
    (hD : ∀ i, Tendsto (fun k => P.real {ω | afterDeparture m (a ω) (d ω) k ≤ i})
      atTop (𝓝 (D.real (Iic i)))) : A = D := by
  apply Measure.ext_of_Iic
  intro i
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (indexed_cdf_limits m i a d ht (hA i) (hD i))

private theorem cdf_of_mass_limits (X : ℕ → Ω → ℕ) (hm : ∀ n, Measurable (X n))
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h : ∀ i, Filter.Tendsto (fun n => P.real (X n ⁻¹' {i})) Filter.atTop (𝓝 (μ.real {i})))
    (i : ℕ) : Filter.Tendsto (fun n => P.real {ω | X n ω ≤ i}) Filter.atTop (𝓝 (μ.real (Iic i))) := by
  induction i with
  | zero =>
    rw [show Iic (0 : ℕ) = {0} by ext y; simp]
    simpa only [Nat.le_zero, Set.preimage, Set.mem_singleton_iff] using h 0
  | succ i ih =>
    have he : Iic (i+1) = Iic i ∪ {i+1} := by ext y; simp; omega
    have hd : Disjoint (Iic i) {i+1} := by simp
    rw [he, measureReal_union hd (measurableSet_singleton _)]
    apply (ih.add (h (i+1))).congr
    intro n
    change _ = P.real (X n ⁻¹' Iic (i+1))
    rw [he, preimage_union, measureReal_union (hd.preimage (X n)) (hm n (measurableSet_singleton _))]
    rfl

/-- For measurable simple streams, the textbook's point-probability limits
give the same law at arrivals and at departures. -/
theorem arrival_departure_laws (m : ℕ) (a d : Ω → Epochs)
    (ha : ∀ j, Measurable (fun ω => (a ω).time j)) (hd : ∀ j, Measurable (fun ω => (d ω).time j))
    (ht : ∀ ω j n, (a ω).time j ≠ (d ω).time n)
    (A D : Measure ℕ) [IsProbabilityMeasure A] [IsProbabilityMeasure D]
    (hA : ∀ i, Filter.Tendsto (fun j => P.real {ω | beforeArrival m (a ω) (d ω) j = i})
      Filter.atTop (𝓝 (A.real {i})))
    (hD : ∀ i, Filter.Tendsto (fun k => P.real {ω | afterDeparture m (a ω) (d ω) k = i})
      Filter.atTop (𝓝 (D.real {i}))) : A = D := by
  apply indexed_state_laws m a d ht
  · exact cdf_of_mass_limits _ (fun j => measurable_const.sub (Epochs.measurable_count hd (ha j))) A hA
  · exact cdf_of_mass_limits _ (fun k => (measurable_const.add (Epochs.measurable_count ha (hd k))).sub_const _) D hD

end LeanQueueingTheory.ContinuousTime.LevelCrossing

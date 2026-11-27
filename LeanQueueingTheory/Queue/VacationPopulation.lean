import LeanQueueingTheory.Queue.VacationEmbedded

/-! # Population decomposition at stationary departures, theorem 6.7 -/
namespace LeanQueueingTheory.Queue.VacationEmbedded
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped Topology

private theorem left_interval : ∀ᶠ z : ℝ in 𝓝[<] 1, z ∈ Set.Ico 0 1 := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1)),
    self_mem_nhdsWithin (s := Set.Iio (1:ℝ))] with z h₁ h₂
  exact ⟨h₁.le,h₂⟩

/-- Left derivative of an arbitrary count PGF at one, with only a finite
first moment. This includes a count identically zero. -/
theorem mean_slope (B : Measure ℕ) [IsProbabilityMeasure B] (hi : Integrable (fun n : ℕ => (n:ℝ)) B) :
    Tendsto (fun z => (1-G B z)/(1-z)) (𝓝[<] 1) (𝓝 (∫ n : ℕ, (n:ℝ) ∂B)) := by
  let f := fun (z : ℝ) (n : ℕ) => ∑ k ∈ range n, z^k
  have bound {z : ℝ} (hz : z ∈ Set.Ico 0 1) (n : ℕ) : ‖f z n‖ ≤ (n:ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun k _ => pow_nonneg hz.1 k)]
    simpa using (sum_le_sum (s := range n) fun k _ => pow_le_one₀ hz.1 hz.2.le (n := k))
  have hint {z : ℝ} (hz : z ∈ Set.Ico 0 1) : Integrable (f z) B :=
    hi.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ (bound hz))
  have limit (n : ℕ) : Tendsto (fun z => f z n) (𝓝[<] 1) (𝓝 (n:ℝ)) := by
    have h (k : ℕ) : Tendsto (fun z : ℝ => z^k) (𝓝[<] 1) (𝓝 1) := by
      simpa only [id_eq,one_pow] using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)).pow k
    simpa [f] using tendsto_finsetSum (range n) (fun k _ => h k)
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := B) (F := f)
    (fun n : ℕ => (n:ℝ)) (.of_forall fun _ => Measurable.of_discrete.aestronglyMeasurable)
    (left_interval.mono fun z hz => ae_of_all _ (bound hz)) hi (ae_of_all _ limit)
  apply ht.congr'
  filter_upwards [left_interval] with z hz
  apply (eq_div_iff (sub_pos.mpr hz.2).ne').mpr
  rw [←integral_mul_const]
  have eq (n : ℕ) : f z n * (1-z) = 1-z^n := geom_sum_mul_neg z n
  simp_rw [eq]
  have hp : Integrable (fun n : ℕ => z^n) B := integral_power B measurable_id ⟨hz.1,hz.2.le⟩
  rw [integral_sub (integrable_const 1) hp]
  simp [G]

theorem empty_mass (Q B A : Measure ℕ) [IsProbabilityMeasure Q] [IsProbabilityMeasure B]
    [IsProbabilityMeasure A] (hb : ∀ᵐ b ∂B, b ≠ 0) (stat : output Q B A = Q)
    (hi : Integrable (fun n : ℕ => (n:ℝ)) B) (ha : Integrable (fun n : ℕ => (n:ℝ)) A) :
    Q.real {0} * (∫ n : ℕ, (n:ℝ) ∂B) = 1-(∫ n : ℕ, (n:ℝ) ∂A) := by
  have hleft := (G_limit Q).mul ((mean_slope A ha).const_sub 1)
  have hright := ((mean_slope B hi).const_mul (Q.real {0})).mul (G_limit A)
  have h := tendsto_nhds_unique_of_eventuallyEq hleft hright (by
    filter_upwards [left_interval] with z hz
    have he := balance Q B A hb stat ⟨hz.1,hz.2.le⟩
    field_simp [(sub_pos.mpr hz.2).ne']
    linear_combination he)
  simpa using h.symm

/-- Ordinary M/G/1 is the same recursion with exactly one initial customer.
Both stationary laws can have infinite mean queue length. -/
theorem independent_population (Q O B A : Measure ℕ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure O] [IsProbabilityMeasure B] [IsProbabilityMeasure A]
    (hb : ∀ᵐ b ∂B, b ≠ 0) (hi : Integrable (fun n : ℕ => (n:ℝ)) B) (hm : 0 < ∫ n : ℕ, (n:ℝ) ∂B)
    (ha : Integrable (fun n : ℕ => (n:ℝ)) A) (stable : (∫ n : ℕ, (n:ℝ) ∂A)<1)
    (vacation : output Q B A = Q) (ordinary : output O (Measure.dirac 1) A = O) :
    HasLaw (fun w : ℕ × ℕ => w.1+w.2) Q (O.prod (VacationBacklog.extra B)) ∧
      IndepFun Prod.fst Prod.snd (O.prod (VacationBacklog.extra B)) := by
  let := VacationBacklog.probability B hi hm
  let plus := fun w : ℕ × ℕ => w.1+w.2
  have mp : Measurable plus := .of_discrete
  let := Measure.isProbabilityMeasure_map (μ := O.prod (VacationBacklog.extra B)) mp.aemeasurable
  refine ⟨⟨mp.aemeasurable,?_⟩,indepFun_prod (X := @id ℕ) (Y := @id ℕ) measurable_id measurable_id⟩
  apply Probability.pgf_ext
  intro z hz
  rw [integral_map mp.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simp only [plus,pow_add]
  rw [integral_prod_mul (fun i : ℕ => z^i) (fun j : ℕ => z^j)]
  change G O z * G (VacationBacklog.extra B) z = G Q z
  rcases hz.2.eq_or_lt with he | hlt
  · rw [he]; simp [G]
  have one : ∀ᵐ b ∂Measure.dirac (1:ℕ), b≠0 := by simp
  have hb₁ := balance O (Measure.dirac 1) A one ordinary hz
  have hb₂ := balance Q B A hb vacation hz
  have idle := empty_mass Q B A hb vacation hi ha
  have idle₁ := empty_mass O (Measure.dirac 1) A one ordinary (integrable_dirac (by simp)) ha
  simp [G] at hb₁
  change (∫ n, z^n ∂O) * ((∫ n, z^n ∂A) - z) = _ at hb₁
  change G O z * (G A z-z) = O.real {0}*(1-z)*G A z at hb₁
  simp at idle₁
  rw [←idle₁] at idle
  have extra := VacationBacklog.pgf B hi hm hz
  change (1-z)*(G (VacationBacklog.extra B) z*(∫ n : ℕ, (n:ℝ) ∂B))=1-G B z at extra
  apply mul_right_cancel₀ (sub_pos.mpr (service_gap A ha stable ⟨hz.1,hlt⟩)).ne'
  calc
    _ = G (VacationBacklog.extra B) z * (G O z*(G A z-z)) := by ring
    _ = G Q z*(G A z-z) := by rw [hb₁,←idle,hb₂,←extra]; ring

end LeanQueueingTheory.Queue.VacationEmbedded

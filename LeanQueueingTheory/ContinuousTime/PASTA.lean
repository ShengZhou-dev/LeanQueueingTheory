import LeanQueueingTheory.ContinuousTime.PoissonProcess
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Data.Finset.Sort

/-! # Poisson arrivals see time averages in the conditional-window formulation
Course theorem 3.2, equations (3.2.21)--(3.2.23). The historical information
used to compute the state is independent of the next Poisson increment.
The conditioning event is a positive probability event for each positive window.
-/
namespace LeanQueueingTheory.ContinuousTime.PASTA
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal
open LeanQueueingTheory.Probability

variable {Ω H E : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}

def arrivals (N : ℝ≥0 → Ω → ℕ) (s h : ℝ≥0) : Set Ω :=
  (fun ω => N (s+h) ω - N s ω) ⁻¹' Ioi 0

omit [IsProbabilityMeasure P] in
theorem arrival_probability (hN : IsPoissonProcess N r P) (s h : ℝ≥0) :
    P.real (arrivals N s h) = 1 - Real.exp (-((r : ℝ)*h)) := by
  have hl := hN.increment_law s (s+h) (le_self_add)
  rw [add_tsub_cancel_left] at hl
  have h0 : (Ioi (0 : ℕ)) = ({0} : Set ℕ)ᶜ := by ext n; simp [Nat.pos_iff_ne_zero]
  change P.real {ω | N (s+h) ω - N s ω ∈ Ioi 0} = _
  rw [hl.measureReal_eq (p := fun n => n ∈ Ioi 0) measurableSet_Ioi]
  change (Poisson.countLaw r h).real (Ioi 0) = _
  rw [h0, probReal_compl_eq_one_sub (measurableSet_singleton _), Poisson.no_arrivals]

/-- All arrival counts available by time s are independent of the future count.
Finite past observations are reconstructed by summing disjoint increments on a
sorted grid. The cylinder-set independence theorem then gives the whole history. -/
theorem independent_past (hN : IsPoissonProcess N r P) (s h : ℝ≥0) :
    IndepFun (fun ω (t : Iic s) => N t ω) (fun ω => N (s+h) ω - N s ω) P := by
  classical
  apply IndepFun.process_indepFun (X := fun (t : Iic s) => N t) (fun t => hN.measurable t)
    ((hN.measurable (s+h)).sub (hN.measurable s))
  intro I
  let ord := I.orderIsoOfFin rfl
  let τ : ℕ → ℝ≥0
    | 0 => 0
    | n+1 => if hn : n < I.card then (ord ⟨n,hn⟩).val.val else
        if n = I.card then s else s+h
  have mt : Monotone τ := by
    apply monotone_nat_of_le_succ
    intro n
    cases n with
    | zero => exact zero_le
    | succ n =>
      simp only [τ]
      split_ifs with hn hn' he he' he''
      all_goals first
        | exact (ord.monotone (show (⟨n, _⟩ : Fin I.card) ≤ ⟨n+1,_⟩ by exact Nat.le_succ n))
        | exact (ord _).val.property
        | exact (ord _).val.property.trans (le_self_add)
        | exact le_self_add
        | exact le_rfl
        | omega
  let k := I.card + 1
  let Δ := fun j ω => N (τ (j+1)) ω - N (τ j) ω
  have hΔ : iIndepFun Δ P := hN.independent_increments.nat mt
  have hm (j : ℕ) : Measurable (Δ j) := (hN.measurable _).sub (hN.measurable _)
  have hdis : Disjoint (Finset.range k) {k} := by simp
  have hi := hΔ.indepFun_finset _ _ hdis hm
  let idx (i : I) := (ord.symm i).val + 1
  have hi_le (i : I) : idx i ≤ k := by
    dsimp [idx,k]
    exact Nat.succ_le_succ (ord.symm i).isLt.le
  let pad (v : (j : Finset.range k) → ℕ) (j : ℕ) :=
    if hj : j < k then v ⟨j, Finset.mem_range.mpr hj⟩ else 0
  let recover := fun v i => ∑ j ∈ Finset.range (idx i), pad v j
  have hmrec : Measurable recover := by
    apply measurable_pi_lambda
    intro i
    apply Finset.measurable_sum
    intro j _
    unfold pad
    split_ifs <;> fun_prop
  have hj := hi.comp hmrec (measurable_pi_apply (⟨k, by simp⟩ : ({k} : Finset ℕ)))
  have hsum (n : ℕ) (ω : Ω) : ∑ j ∈ Finset.range n, Δ j ω = N (τ n) ω := by
    induction n with
    | zero => simp [τ, hN.zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hb : N (τ n) ω ≤ N (τ (n+1)) ω := hN.monotone ω (mt (Nat.le_succ n))
      dsimp [Δ]
      omega
  apply hj.congr
  · apply Eventually.of_forall
    intro ω
    ext i
    change (∑ j ∈ Finset.range (idx i), pad (fun i => Δ i ω) j) = N i.val ω
    calc
      _ = ∑ j ∈ Finset.range (idx i), Δ j ω := by
        apply Finset.sum_congr rfl
        intro j hj'
        simp [pad, (Finset.mem_range.mp hj').trans_le (hi_le i)]
      _ = _ := by rw [hsum]; simp [τ, idx, (ord.symm i).isLt]
  · apply Eventually.of_forall
    intro ω
    change Δ k ω = _
    simp [Δ, τ, k]

/-- The current state may be any measurable function of the available history. -/
theorem conditional_window (hN : IsPoissonProcess N r P) (hr : 0 < r)
    {s h : ℝ≥0} (hh : 0 < h) {history : Ω → H}
    (hi : IndepFun history (fun ω => N (s+h) ω - N s ω) P)
    {state : H → E} (hm : Measurable state) {D : Set E} (hD : MeasurableSet D) :
    cond P (arrivals N s h) ((state ∘ history) ⁻¹' D) = P ((state ∘ history) ⁻¹' D) := by
  have hpos : 0 < P.real (arrivals N s h) := by
    rw [arrival_probability hN]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hr hh)))
  have hn := (ENNReal.toReal_ne_zero.mp hpos.ne').1
  have hm' := (hN.measurable (s+h)).sub (hN.measurable s)
  have hme : MeasurableSet (arrivals N s h) := hm' (measurableSet_Ioi (a := (0 : ℕ)))
  rw [cond_apply hme, Set.preimage_comp]
  unfold arrivals
  rw [hi.symm.measure_inter_preimage_eq_mul (Ioi 0) (state ⁻¹' D) measurableSet_Ioi (hm hD)]
  exact ENNReal.inv_mul_cancel_left hn (measure_ne_top _ _)

/-- Transient PASTA as the right-window limit in (3.2.22). -/
theorem conditional_limit (hN : IsPoissonProcess N r P) (hr : 0 < r)
    (s : ℝ≥0) {history : Ω → H}
    (hi : ∀ h > 0, IndepFun history (fun ω => N (s+h) ω - N s ω) P)
    {state : H → E} (hm : Measurable state) {D : Set E} (hD : MeasurableSet D) :
    Tendsto (fun h : ℝ≥0 => (cond P (arrivals N s h)).real ((state ∘ history) ⁻¹' D))
      (𝓝[>] 0) (𝓝 (P.real ((state ∘ history) ⁻¹' D))) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with h hh
  exact (congrArg ENNReal.toReal (conditional_window hN hr hh (hi h hh) hm hD)).symm

/-- The course theorem with independent service primitives. The queue observation
can depend on the entire arrival history up to s and on the service randomness.
Its nonanticipation with respect to future arrivals follows from these inputs. -/
theorem poisson_arrivals_see_time_averages (hN : IsPoissonProcess N r P) (hr : 0 < r)
    (s : ℝ≥0) {service : Ω → H} (hm : Measurable service)
    (hs : IndepFun service (fun ω t => N t ω) P)
    {state : H × (Iic s → ℕ) → E} (hq : Measurable state) {D : Set E} (hD : MeasurableSet D) :
    let history := fun ω => (service ω, fun (t : Iic s) => N t ω)
    Tendsto (fun h : ℝ≥0 => (cond P (arrivals N s h)).real ((state ∘ history) ⁻¹' D))
      (𝓝[>] 0) (𝓝 (P.real ((state ∘ history) ⁻¹' D))) := by
  apply conditional_limit hN hr s _ hq hD
  intro h _
  let past := fun ω (t : Iic s) => N t ω
  let inc := fun ω => N (s+h) ω - N s ω
  have hp : Measurable past := measurable_pi_lambda _ (fun t => hN.measurable t)
  have hz : Measurable inc := (hN.measurable _).sub (hN.measurable _)
  let μ := P.map service
  let ν := P.map past
  let ξ := P.map inc
  have hS : HasLaw service μ P := ⟨hm.aemeasurable,rfl⟩
  have hP : HasLaw past ν P := ⟨hp.aemeasurable,rfl⟩
  have hZ : HasLaw inc ξ P := ⟨hz.aemeasurable,rfl⟩
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm.aemeasurable
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hp.aemeasurable
  let : IsProbabilityMeasure ξ := Measure.isProbabilityMeasure_map hz.aemeasurable
  let extract := fun f : ℝ≥0 → ℕ => ((fun (t : Iic s) => f t), f (s+h) - f s)
  have he : Measurable extract := (measurable_pi_lambda _ (fun t => measurable_pi_apply t.val)).prodMk
    ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have hi : IndepFun service (fun ω => (past ω, inc ω)) P := hs.comp measurable_id he
  have hpair := (independent_past hN s h).hasLaw_prod hP hZ
  have htr := hi.hasLaw_prod hS hpair
  have hall : HasLaw (fun ω => ((service ω, past ω), inc ω)) ((μ.prod ν).prod ξ) P :=
    (measurePreserving_prodAssoc μ ν ξ).symm.hasLaw.fun_comp htr
  have hleft : HasLaw (fun ω => (service ω, past ω)) (μ.prod ν) P :=
    measurePreserving_fst.hasLaw.fun_comp hall
  exact (indepFun_iff_hasLaw_prodMk_prod hleft hZ).mpr hall

end LeanQueueingTheory.ContinuousTime.PASTA

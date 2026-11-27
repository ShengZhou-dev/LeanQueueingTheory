import LeanQueueingTheory.Markov.BirthDeathProposals
import LeanQueueingTheory.Probability.ExponentialRestart
import LeanQueueingTheory.Probability.ExponentialMoments

/-! # Summable birth–death balance weights can coexist with explosion

At level n+1 the downward rate is twice the preceding upward rate. Hence
the unnormalized balance weights are exactly 2⁻ⁿ. Upward rates grow fast
enough that the probability of taking only upward jumps is positive.
On this event the actual exponential holding times have a finite sum.
-/
namespace LeanQueueingTheory.BirthDeath.Explosion
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Markov LeanQueueingTheory.Probability
open scoped ENNReal NNReal

def up : ℕ → ℝ
  | 0 => 1
  | n+1 => 2^(n+4)*up n

theorem up_pos (n : ℕ) : 0 < up n := by
  induction n with
  | zero => norm_num [up]
  | succ n ih => change 0 < 2^(n+4)*up n; positivity

def rates : Rates where
  birth := up
  death n := 2*up (n-1)
  birth_nonneg n := (up_pos n).le
  death_pos n := mul_pos (by norm_num) (up_pos _)

theorem weight (n : ℕ) : rates.weight n = (1/2:ℝ)^n := by
  have ratio (k : ℕ) : rates.birth k / rates.death (k+1) = 1/2 := by
    change up k/(2*up k)=1/2
    field_simp [(up_pos k).ne']
  simp [Rates.weight,ratio]

theorem balanced : HasSum rates.weight 2 := by
  rw [show rates.weight = fun n => (1/2:ℝ)^n from funext weight]
  have hg := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) < 1 by norm_num)
  norm_num at hg ⊢
  exact hg

def exitRate (n : ℕ) := up n + rates.down n

theorem exit_pos (n : ℕ) : 0 < exitRate n := add_pos_of_pos_of_nonneg (up_pos n) (rates.down_nonneg n)

noncomputable def cut (n : ℕ) : unitInterval :=
  ⟨up n/exitRate n,div_nonneg (up_pos n).le (exit_pos n).le,
    (div_le_one (exit_pos n)).mpr (le_add_of_nonneg_right (rates.down_nonneg n))⟩

noncomputable def step (n : ℕ) (u : unitInterval) := if u ≤ cut n then n+1 else n-1

theorem rejected_bound (n : ℕ) : 1-(cut n:ℝ) ≤ (1/2:ℝ)^(n+2) := by
  cases n with
  | zero => norm_num [cut,exitRate,up,Rates.down]
  | succ n =>
    change 1-up (n+1)/exitRate (n+1) ≤ _
    have he : 1-up (n+1)/exitRate (n+1) = 2*up n/exitRate (n+1) := by
      rw [sub_div' (exit_pos _).ne']
      change (1*(up (n+1)+2*up n)-up (n+1)) / _ = _
      ring
    rw [he]
    calc
      _ ≤ 2*up n/up (n+1) := div_le_div_of_nonneg_left (by positivity [up_pos n]) (up_pos _)
        (le_add_of_nonneg_right (rates.down_nonneg _))
      _ = _ := by
        change 2*up n/(2^(n+4)*up n) = _
        rw [one_div_pow]
        field_simp [(up_pos n).ne']
        ring

noncomputable abbrev uniforms := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
def allUp : Set (ℕ → unitInterval) := {w | ∀ n, w n ≤ cut n}

theorem measurableSet_allUp : MeasurableSet allUp := by
  unfold allUp
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun n => (measurable_pi_apply n) measurableSet_Iic)

theorem positive_escape : (1/2:ℝ) ≤ uniforms.real allUp := by
  let bad := fun n : ℕ => {w : ℕ → unitInterval | cut n < w n}
  have he : allUpᶜ = ⋃ n, bad n := by ext w; simp [allUp,bad]
  have h (n : ℕ) : uniforms (bad n) ≤ ENNReal.ofReal ((1/2:ℝ)^(n+2)) := by
    have hl := (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) n).hasLaw
    rw [show uniforms (bad n) = volume (Ioi (cut n)) from hl.measure_eq (p := fun u => cut n < u) measurableSet_Ioi,
      unitInterval.volume_Ioi]
    exact ENNReal.ofReal_le_ofReal (rejected_bound n)
  have geom : HasSum (fun n : ℕ => (1/2:ℝ)^(n+2)) (1/2) := by
    have g := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ)<1 by norm_num)).mul_right ((1/2:ℝ)^2)
    simpa only [pow_add,show ((1-(1/2:ℝ))⁻¹*(1/2)^2) = 1/2 by norm_num] using g
  have hbad : uniforms allUpᶜ ≤ ENNReal.ofReal (1/2) := calc
    _ ≤ ∑' n, uniforms (bad n) := he ▸ measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1/2:ℝ)^(n+2)) := ENNReal.tsum_le_tsum h
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) geom.summable,geom.tsum_eq]
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
  change uniforms.real allUpᶜ ≤ _ at hh
  rw [probReal_compl_eq_one_sub measurableSet_allUp,ENNReal.toReal_ofReal (by norm_num)] at hh
  linarith

theorem ascending {w : ℕ → unitInterval} (hw : w ∈ allUp) (n : ℕ) :
    MarkedChain.after step n 0 w = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [MarkedChain.after_succ_last,ih,step,if_pos (hw n)]

theorem exit_lower (n : ℕ) : (2:ℝ)^n ≤ exitRate n := by
  have h (k : ℕ) : (2:ℝ)^k ≤ up k := by
    induction k with
    | zero => norm_num [up]
    | succ k ih =>
      have hp : (2:ℝ) ≤ 2^(k+4) := by
        calc
          _ = (2:ℝ)^1 := (pow_one _).symm
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ,up,mul_comm _ (up k)]
      exact mul_le_mul ih hp (by norm_num) (up_pos k).le
  exact (h n).trans (le_add_of_nonneg_right (rates.down_nonneg n))

noncomputable abbrev exponentials := Exponential.gapLaw 1
private local instance expProbability : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one
private local instance sequenceProbability : IsProbabilityMeasure exponentials :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- Trace time is the sum of independent unit exponentials divided by the
total exit rate at each state visited by the embedded jump chain. -/
noncomputable def totalTime (w : ℕ → unitInterval) (e : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (e k) * ENNReal.ofReal (1/exitRate (MarkedChain.after step k 0 w))

private noncomputable def ascendingTime (e : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (e k) * ENNReal.ofReal (1/exitRate k)

private theorem measurable_ascendingTime : Measurable ascendingTime :=
  Measurable.tsum (fun k => (measurable_pi_apply k).ennreal_ofReal.mul_const _)

private theorem ascending_finite : ∀ᵐ e ∂exponentials, ascendingTime e < ⊤ := by
  have hn : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
    have hz : expMeasure 1 (Iic 0) = 0 := by
      rw [← ofReal_measureReal,← cdf_eq_real,cdf_expMeasure_eq zero_lt_one]; simp
    rw [ae_iff]
    exact measure_mono_null (fun x hx => (lt_of_not_ge hx).le) hz
  have hI : Integrable (fun x : ℝ => x) (expMeasure 1) := by simpa using Exponential.integrable_power zero_lt_one 1
  have mean (k : ℕ) : ∫⁻ e, ENNReal.ofReal (e k) ∂exponentials = 1 := by
    have e : HasLaw (fun w : Exponential.Gaps => w k) (expMeasure 1) exponentials :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) k).hasLaw
    calc
      _ = ∫⁻ x, ENNReal.ofReal x ∂expMeasure 1 := e.lintegral_comp ENNReal.measurable_ofReal.aemeasurable
      _ = 1 := by rw [← ofReal_integral_eq_lintegral_ofReal hI hn,Exponential.mean zero_lt_one]; norm_num
  have term (k : ℕ) : (∫⁻ e, ENNReal.ofReal (e k) * ENNReal.ofReal (1/exitRate k) ∂exponentials) =
      ENNReal.ofReal (1/exitRate k) := by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,mean,one_mul]
  apply ae_lt_top measurable_ascendingTime
  apply ne_of_lt
  change ∫⁻ e, (∑' k, ENNReal.ofReal (e k) * ENNReal.ofReal (1/exitRate k)) ∂exponentials < ⊤
  rw [lintegral_tsum (fun k => ((measurable_pi_apply k).ennreal_ofReal.mul_const _).aemeasurable)]
  simp_rw [term]
  have hb (k : ℕ) : 1/exitRate k ≤ (1/2:ℝ)^k := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (exit_lower k)
  have bound := ENNReal.tsum_le_tsum (fun k => ENNReal.ofReal_le_ofReal (hb k))
  apply bound.trans_lt
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ)<1))]
  exact ENNReal.ofReal_lt_top

/-- In the minimal jump construction the system visits infinitely many
different levels in finite time with probability at least one half, despite
its normalized product-form balance law. -/
theorem explosion_probability : (1/2:ℝ) ≤
    (uniforms.prod exponentials).real {z | (∀ n, MarkedChain.after step n 0 z.1 = n) ∧ totalTime z.1 z.2 < ⊤} := by
  let good := {e | ascendingTime e < ⊤}
  have hg : exponentials good = 1 := (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_ascendingTime measurable_const)).mp ascending_finite
  have hsub : allUp ×ˢ good ⊆ {z | (∀ n, MarkedChain.after step n 0 z.1 = n) ∧ totalTime z.1 z.2 < ⊤} := by
    rintro ⟨w,e⟩ ⟨hw,he⟩
    refine ⟨ascending hw,?_⟩
    simpa only [totalTime,ascendingTime,ascending hw] using (show ascendingTime e < ⊤ from he)
  apply positive_escape.trans
  calc
    _ = (uniforms.prod exponentials).real (allUp ×ˢ good) := by
      rw [measureReal_prod_prod,measureReal_def (μ := exponentials),hg,ENNReal.toReal_one,mul_one]
    _ ≤ _ := measureReal_mono hsub

end LeanQueueingTheory.BirthDeath.Explosion

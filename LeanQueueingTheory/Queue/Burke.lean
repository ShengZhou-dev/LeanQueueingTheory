import LeanQueueingTheory.Queue.MultiServer
import LeanQueueingTheory.Probability.PoissonThinning
import Mathlib.Tactic

/-! # Burke's finite-window law by uniformization

Each clock tick increases the population with probability p, decreases it with
probability d(q), or leaves it unchanged. The last-tick recursion keeps the
number of actual departures, including idle clock ticks among nondepartures.
Mixing over the independent Poisson clock gives joint masses on arbitrary
finite partitions, including the queue length at the end of the last window.
-/
namespace LeanQueueingTheory.Queue.Burke
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open LeanQueueingTheory.Probability

def down (d w : ℕ → ℝ) (j : ℕ) : ℝ := w (j+1) * d (j+1)

def other (p : ℝ) (d w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w 0 * (1-p-d 0)
  | j+1 => w (j+1) * (1-p-d (j+1)) + w j * p

/-- Sum of ordered tick histories with exactly a departures and b other ticks. -/
def paths (p : ℝ) (d w : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, 0 => w
  | a+1, 0 => down d (paths p d w a 0)
  | 0, b+1 => other p d (paths p d w 0 b)
  | a+1, b+1 => down d (paths p d w a (b+1)) + other p d (paths p d w (a+1) b)

private theorem down_scaled {p : ℝ} {d π : ℕ → ℝ}
    (he : ∀ j, π (j+1)*d (j+1) = π j*p) (c : ℝ) :
    down d (fun j => c*π j) = fun j => (c*p)*π j := by
  ext j
  simp only [down, mul_assoc, he]
  ring

private theorem other_scaled {p : ℝ} {d π : ℕ → ℝ} (h0 : d 0 = 0)
    (he : ∀ j, π (j+1)*d (j+1) = π j*p) (c : ℝ) :
    other p d (fun j => c*π j) = fun j => (c*(1-p))*π j := by
  ext j
  cases j with
  | zero => simp [other,h0]; ring
  | succ j => dsimp [other]; linear_combination -c * he j

private def coefficient (p : ℝ) (a b : ℕ) : ℝ :=
  ((a+b).choose a : ℝ)*p^a*(1-p)^b

theorem paths_mass {p : ℝ} {d π : ℕ → ℝ} (h0 : d 0 = 0)
    (he : ∀ j, π (j+1)*d (j+1) = π j*p) (c : ℝ) (a b : ℕ) :
    paths p d (fun j => c*π j) a b = fun j => (c * coefficient p a b)*π j := by
  induction a generalizing b with
  | zero =>
    induction b with
    | zero => simp [paths,coefficient]
    | succ b ih =>
      rw [paths, ih, other_scaled h0 he]
      ext j
      simp only [coefficient,pow_succ,Nat.zero_add,Nat.choose_zero_right,
        Nat.cast_one,pow_zero,one_mul,mul_one]
      ring
  | succ a ia =>
    induction b with
    | zero =>
      rw [paths, ia, down_scaled he]
      ext j
      simp only [coefficient,pow_succ,Nat.add_zero,Nat.choose_self,
        Nat.cast_one,pow_zero,one_mul,mul_one]
      ring
    | succ b ib =>
      rw [paths, ia, ib, down_scaled he, other_scaled h0 he]
      ext j
      change _ * π j + _ * π j = _
      have hc : (a+1+(b+1)).choose (a+1) = (a+(b+1)).choose a + (a+1+b).choose (a+1) := by
        rw [show a+1+(b+1) = (a+1+b)+1 by omega, Nat.choose_succ_succ,
          show a+1+b = a+(b+1) by omega]
      simp only [coefficient,hc,Nat.cast_add,pow_succ]
      ring

/-- Poisson mixture of the finite clock histories on a single interval.
The clock parameter is its rate multiplied by the interval's duration. -/
noncomputable def window (p : unitInterval) (d w : ℕ → ℝ) (r : ℝ≥0) (k q : ℕ) : ℝ :=
  (∑' l, ENNReal.ofReal (paths (p : ℝ) d w k l q) * poissonMeasure r {k+l}).toReal

theorem window_mass (p : unitInterval) {d π : ℕ → ℝ} (hπ : ∀ j, 0 ≤ π j)
    (h0 : d 0 = 0) (he : ∀ j, π (j+1)*d (j+1) = π j*p)
    (r : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) (k q : ℕ) :
    window p d (fun j => c*π j) r k q =
      (c*(poissonMeasure (Poisson.keptRate r p)).real {k})*π q := by
  have ht (l : ℕ) : ENNReal.ofReal (paths (p : ℝ) d (fun j => c*π j) k l q) *
      poissonMeasure r {k+l} = (ENNReal.ofReal (c*π q)*poissonMeasure (Poisson.keptRate r p) {k}) *
        poissonMeasure (Poisson.discardedRate r p) {l} := by
    rw [paths_mass h0 he]
    dsimp only
    rw [show c*coefficient (p : ℝ) k l*π q = c*π q*coefficient (p : ℝ) k l by ring,
      ENNReal.ofReal_mul (mul_nonneg hc (hπ q))]
    have hbin : ENNReal.ofReal (coefficient (p : ℝ) k l) = binomial (k+l) p {k} := by
      simp [binomial_singleton,coefficient]
    rw [hbin, mul_assoc, Poisson.poisson_binomial_split_mass, mul_assoc]
  have hn : (∑' l : ℕ, poissonMeasure (Poisson.discardedRate r p) {l}) = 1 := by
    rw [← measure_iUnion (by simp [Pairwise]) (fun j : ℕ => measurableSet_singleton j),
      Set.iUnion_of_singleton, measure_univ]
  simp only [window, ht, ENNReal.tsum_mul_left, hn, mul_one, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg hc (hπ q)), measureReal_def]
  ring

/-- Mass of the event that each successive interval has its specified
departure count, and that the final population is q. -/
noncomputable def joint (p : unitInterval) (d : ℕ → ℝ) (w : ℕ → ℝ)
    (record : List (ℝ≥0 × ℕ)) : ℕ → ℝ :=
  record.foldl (fun v obs => window p d v obs.1 obs.2) w

theorem finite_window_factorization (p : unitInterval) {d π : ℕ → ℝ} (hπ : ∀ j, 0 ≤ π j)
    (h0 : d 0 = 0) (he : ∀ j, π (j+1)*d (j+1) = π j*p)
    (record : List (ℝ≥0 × ℕ)) (c : ℝ) (hc : 0 ≤ c) (q : ℕ) :
    joint p d (fun j => c*π j) record q =
      (c*(record.map (fun obs => (poissonMeasure (Poisson.keptRate obs.1 p)).real {obs.2})).prod)*π q := by
  induction record generalizing c with
  | nil => simp [joint]
  | cons obs rest ih =>
    have hw := funext (window_mass p hπ h0 he obs.1 hc obs.2)
    change joint p d (window p d (fun j => c*π j) obs.1 obs.2) rest q = _
    rw [hw, ih _ (mul_nonneg hc measureReal_nonneg)]
    simp [mul_assoc]

/-- Uniformization in service-rate units uses clock rate a+s. Multiplication
of the clock speed by μ restores physical time, with arrival rate aμ. -/
noncomputable def arrivalChance (a : ℝ≥0) (s : ℕ) : unitInterval :=
  ⟨(a : ℝ)/(a+s), by
    constructor
    · positivity
    · by_cases hz : (a : ℝ)+s = 0
      · simp [hz]
      · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mpr (le_add_of_nonneg_right (Nat.cast_nonneg s))⟩

noncomputable def serviceChance (a : ℝ≥0) (s j : ℕ) : ℝ := (min j s : ℕ)/((a : ℝ)+s)

theorem kept_clock (a μ : ℝ≥0) {s : ℕ} (hs : 0 < s) (t : ℝ≥0) :
    Poisson.keptRate (((a+s)*μ)*t) (arrivalChance a s) = (a*μ)*t := by
  have hd : (a : ℝ)+s ≠ 0 := by positivity
  ext
  change (((a : ℝ)+s)*μ*t)*((a : ℝ)/(a+s)) = a*μ*t
  field_simp

/-- Joint mass for a stationary M/M/s on any finite sequence of consecutive
observation windows, in physical time. The window law is computed from the
uniformized forward birth, death and holding probabilities. -/
theorem mms_output (a μ : ℝ≥0) (s : ℕ) (hs : 0 < s) (hload : (a : ℝ) < s)
    (record : List (ℝ≥0 × ℕ)) (q : ℕ) :
    let π := (MultiServer.rates a s hs none).mass
    joint (arrivalChance a s) (serviceChance a s) π
      (record.map (fun o => (((a+s)*μ)*o.1,o.2))) q =
      π q * (record.map (fun o => (Poisson.countLaw (a*μ) o.1).real {o.2})).prod := by
  let r := MultiServer.rates a s hs none
  have hπ (j : ℕ) : 0 ≤ r.mass j := div_nonneg (r.weight_nonneg j)
    (r.normalizer_pos (MultiServer.infinite_normalizer a s hs hload).summable).le
  have he (j : ℕ) : r.mass (j+1)*serviceChance a s (j+1) = r.mass j*arrivalChance a s := by
    change r.mass (j+1)*((min (j+1) s : ℕ)/((a : ℝ)+s)) = r.mass j*((a : ℝ)/(a+s))
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact congrArg (· / ((a : ℝ)+s)) (r.mass_balance.detailedBalance j).symm
  have hf := finite_window_factorization (arrivalChance a s) hπ
    (by simp [serviceChance]) he (record.map (fun o => (((a+s)*μ)*o.1,o.2))) 1 zero_le_one q
  dsimp only
  rw [mul_comm ((MultiServer.rates a s hs none).mass q)]
  simpa [List.map_map,Function.comp_def, kept_clock a μ hs, Poisson.countLaw] using hf

end LeanQueueingTheory.Queue.Burke

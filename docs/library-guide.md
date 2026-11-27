# Mathematical scope and related libraries

## What is proved

| Module | Checked content | Scope |
| --- | --- | --- |
| `Queue.Lindley` | Waiting-time recursion, nonnegativity, monotone comparison, no-wait condition, completion-time identity | Deterministic sample paths |
| `Queue.FiniteLittle` | Occupancy/residence double counting and a finite average identity | Finite cohorts and discrete observation slots; residence is clipped to the window |
| `Markov.BirthDeath` | Detailed balance and global balance imply each other on the half-line | Algebraic equations; death rate at state zero is unused |
| `Queue.MM1Process` / `MM1Relaxation` / `MM1Palm` | Geometric equilibrium, convergence of probabilities and mean population, FCFS waiting and sojourn laws at a stationary arrival | Any finite initial queue for convergence. Arrival conditioning uses positive arrival rate. |
| `ContinuousTime.Occupancy` | Integral of lifetime indicators equals clipped residence | Actual Lebesgue integrals over a half-open window |
| `ContinuousTime.SamplePath` | Locally finite arrival ledger, measurable population, finite-window area and exact residual identity | No pre-zero customers; finite causal departure times |
| `ContinuousTime.LittleBoundary` | Long-run Little theorem from arrival rate and customer-average sojourn alone | Chronological labels may include simultaneous arrivals. Unbounded sojourns and a finite initial cohort are allowed. |
| `ContinuousTime.Process` | Jointly measurable population from random lifetimes; almost-sure Little theorem | Explicit almost-sure input limits; no CTMC or stationarity construction |
| `Examples.ContinuousTime` | D/D/1 input limits and boundary control discharged; clipped/zero-length windows | End-to-end positive-rate example |
| `Probability.Deterministic` / `Uniform` | Actual probability laws, CDFs, moments, means and variances | Uniform interval has positive length; deterministic law handles zero spread |
| `Probability.Exponential` / `ExponentialMoments` | Survival, conditional memorylessness and its uniqueness characterization, natural and fractional moments | Positive rate; moment integrability proved explicitly |
| `Probability.Erlang` / `ErlangDensity` | Integer Gamma density and CDF from independent exponential stages, one-stage law, concentration and Gaussian fluctuations | The course uses stage rate $r\lambda$ for $r$ stages. Mean and variance also cover unequal rates. |
| `Probability.Hyperexponential` | Finite mixture law, CDF, all natural moments, variability bound and common-rate reduction | Nonnegative normalized weights; mixture is random selection of a component |
| `Probability.Rayleigh` / `GaussianRadius` / `Lognormal` | Rayleigh law of the radius of independent centered Gaussians, CDF and moments. Lognormal density, natural moments and inverse log transform. | Equal coordinate variances in the Rayleigh model, including zero variance. |
| `Probability.Pareto` | CDF, tail, all real-power moment thresholds, finite moments and variance | Distinguishes existence of a probability law from integrability of its moments |
| `Probability.Geometric` / `GeometricProperties` | Both support conventions, normalization, means, variances, tails and conditional memorylessness | Zero-failure endpoint included for moments; conditioning requires positive failure probability |
| `Probability.Poisson` / `PoissonMoments` / `PoissonArrivalCount` | Fixed-time Poisson counts from iid exponential gaps, moments, finite superposition and binomial rare-event limit | `PoissonFromGaps` and `PoissonEpochLaw` prove both directions of the iid exponential gap characterization. |
| `ContinuousTime.PoissonProcess` / `Probability.IndependentArray` | Course theorem 2.1: finite process superposition, including output independent increments | Monotone right-continuous paths, zero initial count, Poisson increment laws; input process independence explicit |
| `Probability.NegativeBinomial` / `Coxian` | Negative-binomial counts and moments, branch selection and stopped exponential phases | Distinguishes lifetime mixtures from weighted sums of lifetimes |
| `ContinuousTime.PoissonRouting` / `InterruptedPoisson` | Independent splitting on actual Bernoulli-marked paths, two-state interrupted Poisson interarrival law | `InterruptedPoissonRenewal` identifies the entire iid interarrival sequence and realizes the inverse construction |
| `ContinuousTime.RenewalEquation` / `EquilibriumInterval` / `SparseRenewalGrid` | Renewal equation, actual equilibrium residual law, finite-dimensional sparse Poisson limit | Positive gaps, finite positive mean, equilibrium first epoch for the limit |
| `Probability.CountMoments` / `TrafficMoments` / `ContinuousTime.MarkovRenewal` | Count moments from point probabilities, standardized moments of iid sums, adjacent-window covariance, measurable semi-Markov interpolation | Explicit integrability and nonexplosion hypotheses |
| `ContinuousTime.PASTA` / `LevelCrossing` | Transient conditional-window PASTA and arrival-before/departure-after state laws | Independent service primitives for PASTA, simple ordered events for level crossing |
| `Markov.FiniteSemigroup` / `BirthDeathProduct` | Forward and backward equations for finite stochastic semigroups, normalized birth–death product laws | Product weights are summable exactly when a normalized balance solution exists |
| `Queue.Performance` / `TwoStateTransient` / `ErlangLoss` / `MultiServer` | Occupancy and residence decomposition, two-state transient solution, Erlang B recursion, Erlang C equilibrium and finite-capacity carried rate | `MultiServerPalm` and `MultiServerTag` derive the stationary FCFS waiting distribution, mean and variance from the marked queue trajectory |
| `ContinuousTime.StationaryLittle` | Expected population equals intensity times the mean sojourn of a typical arrival | Stationary marked first moment, finite positive intensity, two-sided time |
| `Network.JacksonOutput` / `ClosedIrreducible` | Stationary Jackson and Gordon–Newell processes, uniqueness, Jackson input and Poisson output | Open nodes below capacity with a path to an exit, or an irreducible closed routing class at fixed population |
| `Queue.EmbeddedMG1` / `Probability.MixedPoisson` | P–K departure-epoch PGF with the service-time transform | Stationary embedded recursion and finite mean service |
| `Queue.BatchSize` / `Priority` | Customer size bias and strict-priority class mean-value equations | Finite positive batch mean, stable class loads |
| `Markov.PhaseType` / `Probability.DiscretePhase` | Finite absorbing-block exponential and discrete PH approximation | Continuous transient semigroup or finite countdown chains |
| `NetworkCalculus` | Min-plus convolution, delay, backlog, output and tandem systems, sample-path probability bounds | Nonnegative real time, extended bounds, arbitrary finite time splits |
| `Textbook.Chapter02` / `Examples.Chapter02` | Teaching imports and convention/boundary examples | Selected Chapter 2 results, not the whole chapter |
| `Examples.Basic` | Numerical examples, zero arrivals, no waiting, empty cohort and a window-boundary example | Checked consumers of the public API |

The finite identity's rate is **cohort size per observation slot**. It is not
necessarily the arrival rate in that window. The separate continuous-time theory
uses the actual arrivals by the horizon, full customer sojourns, and a proved
right-boundary correction. It includes pathwise and almost-sure Little theorems
from the two input limits, including path-dependent limits. For stationary marked arrivals, the first-moment
measure factors into Lebesgue time and the intensity measure of sojourn marks.
This proves the stationary expectation identity. Relating single-path averages to
those expectations requires ergodic hypotheses. The stationary M/M/s departure theorem is linked under Burke in the curriculum.
The open Jackson and closed Gordon–Newell chains have unique product-form equilibria under their respective routing assumptions.
The M/M/1 model permits zero arrivals but requires a positive service rate and
arrival rate strictly below service rate. Its expectation is obtained from a
summable first moment, with an explicit integrability theorem.

## Existing work and project positioning

The November 2026 source review covered the following projects.

- Mathlib has probability measures, Poisson/exponential/geometric distributions,
  independent increments infrastructure, a strong law, invariant kernels and
  reversible kernels. The checked `v4.33.1` source did not contain named queueing
  modules matching the textbook core.
- [AppliedModelingLib](https://github.com/nikhgarg/AppliedModelingLib/blob/main/AppliedModelingLib/Queueing.lean)
  has substantial queueing developments, including Lindley recursions, M/M/1,
  stationary/Palm interfaces and many-server modules. Selected source files and
  their interfaces were inspected at commit
  `194edcc95df74806a39b961d10dedddc6e730cce`. The Lindley recursion source
  was compiled on our toolchain with import-only adjustments, and its recurrence
  adapter and axiom closure passed. The whole project was not rebuilt or audited.
- [Pythia](https://github.com/athanor-ai/pythia/tree/65404339b5c6fe8004d91fdd9c0c14ceb0bf7cd3/Pythia/Queueing)
  has Erlang B formula properties and a Little-law limit-transfer theorem that
  **assumes** the sample-path identity and the relevant limits.
- [LeanInfoTheory](https://github.com/serhatemrecoban/LeanInfoTheory)
  is the organizational inspiration. Its finite information-theoretic Markov
  structure is not a replacement for a continuous-time queueing process.

The library is independently written on Mathlib. It does not vendor or
require the other libraries. The generic `Lindley.eq_waiting_of_recursion` adapter
has been tested against AppliedModelingLib's exact pinned recurrence. The
[interface review](reuse-and-continuous-time.pdf) records decisions for
uniformization, trajectory, Palm/PASTA and occupation interfaces, including the
upstream `v4.30.0-rc2` versus local `v4.33.1` toolchain difference.
No claim of being the first Lean queueing library is made.

The exponential interarrival construction now produces an `IsPoissonProcess` on the same sample space. The residual interarrival stream at a deterministic horizon is independent of the count so far and has the original product law. This gives joint increment laws for every finite ordered grid. The pinned AppliedModelingLib also proves this result; its exponential foundation has three elaboration errors with our Mathlib version. The proof here uses the library's existing epoch counter.

For a stationary uniformized M/M/s, Burke’s output theorem gives a Poisson departure process with the arrival rate and proves that the current queue length is independent of the entire observed departure history. For finite-phase QBDs with a finite boundary, the phase-average drift criterion, matrix-geometric stationary layers, boundary normalization and embedded departure probabilities are proved. The textbook index records counterexamples to the printed rate iteration, boundary multipliers and the use of the boundary up block in the homogeneous departure kernel.

For ordinary nonarithmetic renewals with finite mean, the library proves Blackwell’s window limit and the deterministic-time limits of both age and residual life. For equilibrium renewal counts, the variance-to-mean ratio tends to the squared coefficient of variation under a finite second gap moment. With a finite third gap moment the third central count moment divided by the expected count also has the textbook limit (2.2.12). Both proofs include lattice laws.

The finite-buffer virtual-circuit model gives separate arrival-epoch laws for the first and a typical admitted customer. Service, vacation and setup periods require finite means. Integrating these waiting laws gives the queue-occupancy formula for both admission policies and the service-end formula for partial-batch admission. See the [seven recomputed figures](virtual-circuit.pdf), [100 parameter cases](virtual-circuit.csv) and [NumPy calculation](../scripts/virtual_circuit.py).

For stationary FCFS M/G/1, the weak workload generator yields the Pollaczek–Khinchine waiting-time transform. With finite second service moment and load below one, the library first proves that the waiting time has finite mean and then computes it. For open G-networks with single-customer removals, a product of geometric probability laws satisfies global balance under the coupled traffic equations. For mixed BCMP networks, the four service disciplines compose with independent class routing, chain-dependent Poisson input and fixed closed-chain populations. Preemptive-resume LCFS, processor sharing and infinite servers allow nonnegative service times of finite positive mean, including atoms. The normalized product law with its population factor is stationary for the residual-work process under finite mean event intensity.

The finite PH generator determines the absorption law, all moments and its complex Laplace transform on the closed right half-plane. Independent continuous and discrete PH durations have the textbook block convolution law. A Poisson count over an independent PH duration has an explicit discrete PH representation, including the probability of no arrivals. The PH modules identify the age and residual life under stationary interval sampling and the minimum and maximum of independent absorption times. In the multiple-vacation model, [the finite-state counterexample](../LeanQueueingTheory/Queue/EmptyVacation.lean) gives an empty-vacation transform of 1/9 where equations (7.6.118) and (7.6.131) give 2/9. [The corrected empty-state balance](../LeanQueueingTheory/Queue/PeriodTransform.lean) accounts for both entry into and exit from an empty vacation. The other recursions in theorems 7.23 and 7.25 are tracked separately in each item's scope.

A single packet arriving at time one and leaving at five gives a counterexample to the printed stochastic delay theorem 8.12. A busy-period service hypothesis yields the stated tail bound. Both proofs are public in the `NetworkCalculus` modules.

English references are used to check parameter conventions and assumptions.
In particular, the geometric success/failure convention, ordinary versus
stationary renewal processes, and the distinct state-balance and Poisson-output
Burke statements have separate entries. The source books and extracted pages
remain local and excluded from Git.

The [initial audit](audit-and-roadmap.pdf) and
[interface/continuous-time report](reuse-and-continuous-time.pdf) are
historical snapshots. The latter inspected selected interfaces, not the whole
upstream construction. A subsequent source review identified AppliedModelingLib's
[concrete M/M/1 stationary Palm PASTA construction](https://github.com/nikhgarg/AppliedModelingLib/blob/194edcc95df74806a39b961d10dedddc6e730cce/AppliedModelingLib/Queueing/MM1/ForwardReverse/MarkedPalm.lean).
It is a reuse candidate, not a theorem currently imported into this library.

The optional upstream compatibility probe is reproducible separately from the
production build. It downloads one pinned public source file and verifies its
Git blob before compiling; `--source PATH` uses an exact local copy offline:

```sh
python3 scripts/probe_applied_modeling.py
```

This probe does not add an upstream Lake dependency or run the upstream project's
workflows. The reviewed file hashes are in `docs/reuse-review.json`.

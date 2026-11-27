import LeanQueueingTheory.ContinuousTime.PoissonMarks
import LeanQueueingTheory.Probability.Memoryless
import LeanQueueingTheory.Probability.Deterministic
import LeanQueueingTheory.Probability.Uniform
import LeanQueueingTheory.Probability.ExponentialMoments
import LeanQueueingTheory.Probability.ErlangDensity
import LeanQueueingTheory.Probability.Hyperexponential
import LeanQueueingTheory.Probability.GaussianRadius
import LeanQueueingTheory.Probability.Lognormal
import LeanQueueingTheory.Probability.Pareto
import LeanQueueingTheory.Probability.GeometricProperties
import LeanQueueingTheory.Probability.PoissonMoments
import LeanQueueingTheory.Probability.PoissonArrivalCount
import LeanQueueingTheory.ContinuousTime.PoissonProcess
import LeanQueueingTheory.Probability.Coxian
import LeanQueueingTheory.Probability.NegativeBinomial
import LeanQueueingTheory.Probability.TrafficMoments
import LeanQueueingTheory.ContinuousTime.PoissonRouting
import LeanQueueingTheory.ContinuousTime.InterruptedPoissonRenewal
import LeanQueueingTheory.ContinuousTime.EquilibriumInterval
import LeanQueueingTheory.ContinuousTime.SparseRenewal
import LeanQueueingTheory.ContinuousTime.SparseRenewalGrid
import LeanQueueingTheory.ContinuousTime.MarkovRenewal
import LeanQueueingTheory.ContinuousTime.RenewalEquation
import LeanQueueingTheory.ContinuousTime.ModulatedPoisson
import LeanQueueingTheory.ContinuousTime.RenewalReward
import LeanQueueingTheory.ContinuousTime.RenewalShortWindow
import LeanQueueingTheory.Markov.FiniteSemigroup

/-!
# 通信网理论基础 · Chapter 2

Definitions 2.1–2.12 use probability measures for lifetimes and counts. Coxian
uses sequential exponential phases with random exit. Negative binomial counts
have separate failure-count and trial-count laws. Definitions 2.13–2.14
share one marked renewal kernel and the same nonexplosive epoch sequence.

Theorems 2.1 and 2.2 give closure of Poisson processes under independent
superposition and routing. Theorem 2.5 concerns the ratio of the second and
third central moments of traffic counts to their mean, at a fixed horizon.
For theorems 2.3, 2.4 and 2.6, see the marked-clock construction, equilibrium,
and small-window hypotheses in the respective modules.

The curriculum map in `docs/textbook-coverage.json` lists the checked statements,
source pages and remaining gaps, including the initialization issue in 2.6.
-/

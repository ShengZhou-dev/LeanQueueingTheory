import Mathlib.Probability.Independence.Process.Basic
import LeanQueueingTheory.ContinuousTime.CategoricalClocks
import LeanQueueingTheory.ContinuousTime.PoissonEpochLaw

/-! # Independence on the full path sigma-algebras of labeled clocks -/
namespace LeanQueueingTheory.ContinuousTime.CategoricalClocks
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Probability Categorical IsPoissonProcess
open scoped NNReal
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace L] [MeasurableSingletonClass L]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (p : PMF L)
  (N : CountPath Ω) {r : ℝ≥0} (clock : IsPoissonProcess N r P)

include clock in
theorem independent : iIndepFun (fun i z t => stream N i t z) (P.prod (marks p)) := by
  classical
  apply iIndepFun.iIndepFun_process (fun i t => measurable_stream N clock i t)
  intro I J
  let s := Finset.univ.biUnion J
  let t := observationGrid s
  have joint := grid_by_label p N clock t (monotone_observationGrid s)
  let D := fun (i : L) (z : Ω × (ℕ → L)) => gridCounts (stream N i) t z
  have hD : iIndepFun D (P.prod (marks p)) := (iIndepFun_iff_hasLaw_pi_pi
    (fun i => (measurePreserving_eval _ i).hasLaw.comp joint)).mpr joint
  let embed (i : I) (j : J i) : s := ⟨j,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,j.property⟩⟩
  let f (i : I) (v : Fin s.card → ℕ) (j : J i) := recover s v (embed i j)
  have hi := (hD.precomp (g := (Subtype.val : I → L)) Subtype.val_injective).comp f
    (fun _ => Measurable.of_discrete)
  apply hi.congr
  intro i
  exact Filter.Eventually.of_forall fun z => funext fun j =>
    congrFun (recover_grid (processes p N clock i) s z) (embed i j)

end LeanQueueingTheory.ContinuousTime.CategoricalClocks

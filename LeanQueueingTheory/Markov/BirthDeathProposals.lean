import LeanQueueingTheory.Markov.BoundedBirthDeath
import LeanQueueingTheory.Markov.StationaryProposals
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # Actual arrival and service marks for a bounded birth–death chain

A single uniform innovation proposes an upward transition, a downward
transition, or a self-transition. The two thresholds may coincide and the
corresponding destination states may coincide at the empty boundary.
-/
namespace LeanQueueingTheory.BirthDeath.Rates.Clock
open MeasureTheory ProbabilityTheory Set
open LeanQueueingTheory.Markov
open scoped ENNReal NNReal
variable {r : Rates} (C : Clock r)

noncomputable def birthCut (i : ℕ) : unitInterval :=
  ⟨r.birth i/C.speed,div_nonneg (r.birth_nonneg i) C.speed.coe_nonneg,
    (div_le_one (show 0 < (C.speed:ℝ) from C.positive)).mpr ((le_add_of_nonneg_right (r.down_nonneg i)).trans (C.dominates i))⟩

noncomputable def activeCut (i : ℕ) : unitInterval :=
  ⟨(r.birth i+r.down i)/C.speed,div_nonneg (add_nonneg (r.birth_nonneg i) (r.down_nonneg i)) C.speed.coe_nonneg,
    (div_le_one (show 0 < (C.speed:ℝ) from C.positive)).mpr (C.dominates i)⟩

noncomputable def propose (i : ℕ) (u : unitInterval) :=
  if u ≤ C.birthCut i then i+1 else if u ≤ C.activeCut i then i-1 else i

@[fun_prop] theorem measurable_propose (i : ℕ) : Measurable (C.propose i) :=
  Measurable.ite measurableSet_Iic measurable_const (Measurable.ite measurableSet_Iic measurable_const measurable_const)

private theorem restricted_constant {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : Measure S) (A : Set S) (hA : MeasurableSet A) (f : S → T) (c : T) (hf : ∀ s ∈ A, f s = c) :
    (μ.restrict A).map f = μ A • Measure.dirac c := by
  have eq : f =ᵐ[μ.restrict A] fun _ => c := (ae_restrict_mem hA).mono hf
  rw [Measure.map_congr eq,Measure.map_const,Measure.restrict_apply_univ]

theorem propose_law (i : ℕ) : HasLaw (C.propose i) (C.kernel i) volume := by
  let b := C.birthCut i
  let d := C.activeCut i
  have hbd : b ≤ d := div_le_div_of_nonneg_right (le_add_of_nonneg_right (r.down_nonneg i)) C.speed.coe_nonneg
  have part : (volume : Measure unitInterval) =
      (volume.restrict (Iic b) + volume.restrict (Ioc b d)) + volume.restrict (Ioi d) := by
    have h1 : Iic b ∪ Ioc b d = Iic d := by ext x; simp; grind
    have sep : Disjoint (Iic b) (Ioc b d) := Set.disjoint_left.mpr (fun _ h k => k.1.not_ge h)
    rw [← Measure.restrict_union sep measurableSet_Ioc,h1,
      ← compl_Iic,Measure.restrict_add_restrict_compl measurableSet_Iic]
  refine ⟨(C.measurable_propose i).aemeasurable,?_⟩
  conv_lhs => rw [part,Measure.map_add _ _ (C.measurable_propose i),Measure.map_add _ _ (C.measurable_propose i)]
  rw [restricted_constant volume (Iic b) measurableSet_Iic (C.propose i) (i+1) (fun _ hu => if_pos hu),
    restricted_constant volume (Ioc b d) measurableSet_Ioc (C.propose i) (i-1) (fun u hu => by
      change (if u ≤ b then i+1 else if u ≤ d then i-1 else i) = _
      rw [if_neg hu.1.not_ge,if_pos hu.2]),
    restricted_constant volume (Ioi d) measurableSet_Ioi (C.propose i) i (fun u hu => by
      have hd : d < u := hu
      change (if u ≤ b then i+1 else if u ≤ d then i-1 else i) = _
      rw [if_neg (hbd.trans_lt hd).not_ge,if_neg hd.not_ge]),
    unitInterval.volume_Iic,unitInterval.volume_Ioc,unitInterval.volume_Ioi]
  have diff : (d:ℝ)-(b:ℝ) = r.down i/C.speed := by
    change (r.birth i+r.down i)/C.speed-r.birth i/C.speed = _
    rw [add_div,add_sub_cancel_left]
  have stay : 1-(d:ℝ) = 1-r.birth i/C.speed-r.down i/C.speed := by
    change 1-(r.birth i+r.down i)/C.speed = _
    rw [add_div,sub_add_eq_sub_sub]
  rw [diff,stay]
  rfl

/-- At a stationary proposal of a specified type, the pre-proposal level and
all later uniform innovations retain their unconditioned product law. -/
theorem tagged (π : Measure ℕ) [IsProbabilityMeasure π] (hπ : C.kernel.Invariant π) (n : ℕ)
    {A : Set ℕ} {B : Set unitInterval} {F : Set (ℕ → unitInterval)} (hB : MeasurableSet B) (hF : MeasurableSet F) :
    let M := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
    (π.prod M) {z | MarkedChain.after C.propose n z.1 z.2 ∈ A ∧ z.2 n ∈ B ∧
      LeanQueueingTheory.Probability.IidSequence.suffix (n+1) z.2 ∈ F} = π A * (volume B * M F) :=
  MarkedChain.tagged_proposal C.propose C.measurable_propose volume C.kernel C.propose_law π hπ n .of_discrete hB hF

end LeanQueueingTheory.BirthDeath.Rates.Clock

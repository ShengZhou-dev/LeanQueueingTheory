import Mathlib.Tactic

/-! # Boundary event intensities for single and multiple vacations

Classify a completed period by its mode, splitting vacation endings by the
presence of admitted work. A shutdown interrupted by an arrival is followed
by service and yields no *completed* shutdown. Between successive classified
events the unrecorded interruption can therefore give a busy-to-busy edge.
-/
namespace LeanQueueingTheory.Queue.VacationFlow

inductive Mode | shutdown | emptyVacation | loadedVacation | idle | setup | busy
  deriving DecidableEq

instance : Fintype Mode where
  elems := {.shutdown,.emptyVacation,.loadedVacation,.idle,.setup,.busy}
  complete x := by cases x <;> decide

inductive Policy | single | multiple
  deriving DecidableEq

open Mode
open scoped Matrix

def allowed (p : Policy) : Mode → Mode → Prop
  | shutdown, y => y = emptyVacation ∨ y = loadedVacation
  | emptyVacation, y => if p = .single then y = idle else y = emptyVacation ∨ y = loadedVacation
  | loadedVacation, y => y = setup
  | idle, y => y = setup
  | setup, y => y = busy
  | busy, y => y = busy ∨ y = shutdown

instance (p : Policy) (i j : Mode) : Decidable (allowed p i j) := by
  cases p <;> cases i <;> dsimp [allowed] <;> infer_instance

/-- Edge intensities per unit time can include any queue lengths and arrival
phases. Stationarity equates incoming and outgoing intensities at each mode. -/
structure Flow (p : Policy) where
  edge : Mode → Mode → ℝ
  nonneg : ∀ i j, 0 ≤ edge i j
  support : ∀ i j, ¬allowed p i j → edge i j = 0
  balance : ∀ i, ∑ j, edge i j = ∑ j, edge j i

/-- Obtain mode intensities from a stationary embedded chain on arbitrary
finite queue-length/phase spaces. The weights may be scaled by the calendar
event rate; normalization of their total is unnecessary. -/
noncomputable def ofStationary {p : Policy} (A : Mode → Type*) [∀ i, Fintype (A i)]
    (w : ∀ i, A i → ℝ) (K : ∀ i, A i → ∀ j, A j → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hk : ∀ i a j b, 0 ≤ K i a j b)
    (row : ∀ i a, ∑ j, ∑ b, K i a j b = 1)
    (stationary : ∀ i a, ∑ j, ∑ b, w j b * K j b i a = w i a)
    (route : ∀ i a j b, ¬allowed p i j → K i a j b = 0) : Flow p where
  edge i j := ∑ a, ∑ b, w i a * K i a j b
  nonneg i j := Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => mul_nonneg (hw i a) (hk i a j b)
  support i j h := by simp [route _ _ _ _ h]
  balance i := by
    calc
      (∑ j, ∑ a, ∑ b, w i a * K i a j b) = ∑ a, w i a := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, row, mul_one]
      _ = ∑ j, ∑ b, ∑ a, w j b * K j b i a := by
        conv_lhs => enter [2,a]; rw [←stationary i a]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

noncomputable def intensity {p} (F : Flow p) (i : Mode) : ℝ := ∑ j, F.edge i j

private theorem modes : (Finset.univ : Finset Mode) =
    {shutdown, emptyVacation, loadedVacation, idle, setup, busy} := by decide

private theorem total (f : Mode → ℝ) : ∑ i, f i =
    f shutdown + f emptyVacation + f loadedVacation + f idle + f setup + f busy := by
  rw [modes]
  simp [Finset.sum_insert,add_assoc]

/-- Intensities at each destination mark before aggregation. A mark can
contain both the actual queue length and the arrival phase; in particular
whole-batch kernels can depend on the starting queue length. -/
theorem destination_balance {p : Policy} {A : Mode → Type*} [∀ i, Fintype (A i)]
    (w : ∀ i, A i → ℝ) (K : ∀ i, A i → ∀ j, A j → ℝ)
    (stationary : ∀ i a, ∑ j, ∑ b, w j b * K j b i a = w i a)
    (route : ∀ i a j b, ¬allowed p i j → K i a j b = 0) (j : Mode) (b : A j) :
    let flux := fun i => ∑ a, w i a * K i a j b
    w j b = match j with
      | shutdown => flux busy
      | emptyVacation | loadedVacation => flux shutdown + (if p=.multiple then flux emptyVacation else 0)
      | idle => if p=.single then flux emptyVacation else 0
      | setup => flux loadedVacation + flux idle
      | busy => flux setup + flux busy := by
  have z (i j : Mode) (b : A j) (h : ¬allowed p i j) : (∑ a, w i a * K i a j b) = 0 := by
    simp [route _ _ _ _ h]
  have h := (stationary j b).symm
  rw [total] at h
  cases p <;> cases j <;> simpa (disch := decide) [z] using h

/-- Repeated empty vacations. Starting a vacation after shutdown or after an
empty completion uses the same empty-to-empty phase kernel. -/
theorem empty_retrials {I : Type*} [Fintype I] [DecidableEq I]
    (shutdownEnds emptyEnds : I → ℝ) (V U : Matrix I I ℝ)
    (stationary : ∀ j, emptyEnds j = ∑ i, (shutdownEnds i + emptyEnds i)*V i j)
    (inv : (1-V)*U=1) :
    emptyEnds = (shutdownEnds ᵥ* V) ᵥ* U := by
  have h : emptyEnds = (shutdownEnds + emptyEnds) ᵥ* V := funext stationary
  rw [Matrix.add_vecMul] at h
  have ht : emptyEnds ᵥ* (1-V) = shutdownEnds ᵥ* V := by
    rw [Matrix.vecMul_sub,Matrix.vecMul_one]
    exact sub_eq_iff_eq_add.mpr h
  rw [←ht,Matrix.vecMul_vecMul,inv,Matrix.vecMul_one]

/-- Equation (7.6.65). Every vacation eventually leads to one setup, either
directly, or via an idle interval if a single vacation ends empty. -/
theorem single_flow (F : Flow .single) :
    intensity F setup = intensity F emptyVacation + intensity F loadedVacation ∧
    intensity F emptyVacation + intensity F loadedVacation = intensity F shutdown := by
  have h0 := F.balance emptyVacation
  have h1 := F.balance loadedVacation
  have h2 := F.balance idle
  have h3 := F.balance setup
  simp only [intensity,total] at *
  simp (disch := decide) only [F.support] at *
  constructor <;> linarith

/-- Equation (7.6.116). Empty vacation completions initiate a retrial. Only
nonempty completions contribute to the shutdown/setup intensity. -/
theorem multiple_flow (F : Flow .multiple) :
    intensity F setup = intensity F loadedVacation ∧
    intensity F loadedVacation = intensity F shutdown := by
  have h0 := F.balance emptyVacation
  have h1 := F.balance loadedVacation
  have h2 := F.balance idle
  have h3 := F.balance setup
  simp only [intensity,total] at *
  simp (disch := decide) only [F.support] at *
  constructor <;> linarith

end LeanQueueingTheory.Queue.VacationFlow

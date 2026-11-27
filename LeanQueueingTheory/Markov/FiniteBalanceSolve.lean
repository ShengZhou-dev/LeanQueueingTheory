import LeanQueueingTheory.Markov.PhaseCorrector
import LeanQueueingTheory.Markov.GeometricDrift

/-! # Solving a finite communicating chain including its normalization -/
namespace LeanQueueingTheory.Markov.FiniteInvariant
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal
variable {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
noncomputable def augmented (P : Matrix I I ℝ) : Matrix I I ℝ := 1-P+(Matrix.of fun _ _ => (1:ℝ))
noncomputable def solution (P : Matrix I I ℝ) : I → ℝ := (fun _ => 1) ᵥ* (augmented P)⁻¹

theorem solved_row (P : Matrix I I ℝ) (nn : ∀ i j,0≤P i j) (row : ∀ i,∑ j,P i j=1)
    (reach : ∀ i j,Relation.ReflTransGen (fun i j => 0<P i j) i j) :
    IsUnit (augmented P) ∧ (∀ i,0≤solution P i) ∧ (∑ i,solution P i)=1 ∧ solution P ᵥ* P=solution P := by
  obtain ⟨p,hp,unit,stat⟩:=stationary_row P nn row
  let W : Matrix I I ℝ:=fun _ _ => 1
  have wx (x : I → ℝ) : W *ᵥ x=fun _ => ∑ i,x i := by ext i; simp [W,mulVec,dotProduct]
  have px (c : ℝ) : p ⬝ᵥ (fun _ => c)=c := by simp [dotProduct,←Finset.sum_mul,unit]
  have ker (x : I → ℝ) (h : augmented P *ᵥ x=0) : x=0 := by
    have eq:=congrArg (p ⬝ᵥ ·) h
    change (1-P+W) *ᵥ x=0 at h
    change p ⬝ᵥ ((1-P+W) *ᵥ x)=_ at eq
    simp only [add_mulVec,sub_mulVec,one_mulVec,wx,dotProduct_add,dotProduct_sub,dotProduct_mulVec,
      stat,sub_self,zero_add,px,dotProduct_zero] at eq
    rw [add_mulVec,sub_mulVec,one_mulVec,wx,eq] at h
    change x-P *ᵥ x+0=0 at h
    obtain ⟨c,hc⟩:=QuasiBirthDeath.harmonic_constant P nn row reach x ((sub_eq_zero.mp (by simpa using h)).symm)
    have f:=funext hc
    rw [f] at eq
    have card : (Fintype.card I:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_eq_zero,card,false_or] at eq
    exact f.trans (by rw [eq]; rfl)
  have u : IsUnit (augmented P) := Matrix.mulVec_injective_iff_isUnit.mp (fun x y h => sub_eq_zero.mp
    (ker (x-y) (by rw [mulVec_sub,h,sub_self])))
  have eq : p ᵥ* augmented P=fun _ => 1 := by
    simp only [augmented,vecMul_add,vecMul_sub,vecMul_one,stat,sub_self,zero_add]
    ext i; simp [vecMul,dotProduct,unit]
  have id:=congrArg (· ᵥ* (augmented P)⁻¹) eq
  rw [vecMul_vecMul,mul_nonsing_inv _ ((augmented P).isUnit_iff_isUnit_det.mp u),vecMul_one] at id
  change p=solution P at id
  exact ⟨u,id ▸ hp,id ▸ unit,id ▸ stat⟩

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem exact_stationary (K : Kernel I I) [IsMarkovKernel K] (r : ℝ≥0)
    (reach : ∀ i j,Relation.ReflTransGen (fun i j => 0<(K i).real {j}) i j) :
    ∃ π : Measure I,IsProbabilityMeasure π ∧ (∀ t,(Uniformization.transition K r t).Invariant π) ∧
      ∀ i,π.real {i}=solution (fun x y => (K x).real {y}) i := by
  let P : Matrix I I ℝ:=fun x y => (K x).real {y}
  obtain ⟨_,nn,unit,stat⟩:=solved_row P (fun _ _ => measureReal_nonneg) (fun i => real_sum_one (K i)) reach
  have bal (j : I) : HasSum (fun i => solution P i*(K i).real {j}) (solution P j) := by
    rw [←congrFun stat j]; exact hasSum_fintype _
  obtain ⟨π,hπ,inv,e⟩:=StationaryLimit.measure_of_balance K (solution P) nn (unit ▸ hasSum_fintype _) bal
  let :=hπ
  exact ⟨π,hπ,fun _ => Uniformization.invariant K inv _,e⟩

end LeanQueueingTheory.Markov.FiniteInvariant

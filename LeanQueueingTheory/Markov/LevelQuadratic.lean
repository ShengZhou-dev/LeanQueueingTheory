import LeanQueueingTheory.Markov.LevelResolvent

/-! # The least rate matrix in the generator equation R²D+RA+B=0 -/
namespace LeanQueueingTheory.Markov.QuasiBirthDeath.Green
open Matrix
open scoped ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I]
def Finite (A : Mat I I) := ∀ i j,A i j≠⊤
def Positive (A : Matrix I I ℝ) := ∀ i j,0≤A i j
noncomputable def lift (A : Matrix I I ℝ) : Mat I I:=fun i j => ENNReal.ofReal (A i j)

omit [DecidableEq I] in
theorem finite_mul {A B : Mat I I} (a : Finite A) (b : Finite B) : Finite (A*B) :=
  fun i j => ENNReal.sum_ne_top.mpr (fun k _ => ENNReal.mul_ne_top (a i k) (b k j))

omit [DecidableEq I] [Fintype I] in
theorem real_add {A B : Mat I I} (a : Finite A) (b : Finite B) : real (A+B)=real A+real B :=
  Matrix.ext fun i j => ENNReal.toReal_add (a i j) (b i j)

omit [DecidableEq I] [Fintype I] in
theorem lift_add {A B : Matrix I I ℝ} (a : Positive A) (b : Positive B) : lift (A+B)=lift A+lift B :=
  Matrix.ext fun i j => ENNReal.ofReal_add (a i j) (b i j)

omit [DecidableEq I] in
theorem lift_mul {A B : Matrix I I ℝ} (a : Positive A) (b : Positive B) : lift (A*B)=lift A*lift B := by
  ext i j
  simp only [lift,Matrix.mul_apply,ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (a i k) (b k j)),ENNReal.ofReal_mul (a i _) ]

theorem least_real (B S D : Mat I I) (b : Finite B) (s : Finite S) (d : Finite D) (r : Finite (rate B S D)) :
    let R:=real (rate B S D)
    R=real B+R*real S+R^2*real D ∧
    ∀ T : Matrix I I ℝ,Positive T → T=real B+T*real S+T^2*real D → ∀ i j,R i j≤T i j := by
  let R:=rate B S D
  have p {A : Mat I I} : Positive (real A) := fun _ _ => ENNReal.toReal_nonneg
  have mul {A C : Matrix I I ℝ} (a : Positive A) (c : Positive C) : Positive (A*C) :=
    fun i j => Finset.sum_nonneg fun k _ => mul_nonneg (a i k) (c k j)
  have sum {A C : Matrix I I ℝ} (a : Positive A) (c : Positive C) : Positive (A+C) := fun i j => add_nonneg (a i j) (c i j)
  have lr {A : Mat I I} (a : Finite A) : lift (real A)=A := Matrix.ext fun i j => ENNReal.ofReal_toReal (a i j)
  constructor
  · have eq:=congrArg real (rate_equation B S D)
    simp only [pow_two] at eq ⊢
    rw [real_add (A := B+rate B S D*S) (fun i j => ENNReal.add_ne_top.mpr ⟨b i j,finite_mul r s i j⟩) (finite_mul (finite_mul r r) d),
      real_add b (finite_mul r s),real_mul _ _ r s,real_mul _ _ (finite_mul r r) d,real_mul _ _ r r] at eq
    exact eq
  · intro T t fix i j
    have eq:=congrArg lift fix
    rw [pow_two,lift_add (sum p (mul t p)) (mul (mul t t) p),lift_add p (mul t p),lift_mul t p,
      lift_mul (mul t t) p,lift_mul t t,lr b,lr s,lr d] at eq
    rw [←pow_two] at eq
    have le:=rate_least B S D (lift T) eq.ge i j
    simpa only [real,lift,ENNReal.toReal_ofReal (t i j)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top le

/-- With uniformization speed v, R=B'+RS'+R²D' is exactly the
unscaled generator quadratic. -/
theorem generator_quadratic (R A B D : Matrix I I ℝ) {v : ℝ} (pos : 0<v) :
    R=v⁻¹ • B+R*(1+v⁻¹ • A)+R^2*(v⁻¹ • D) ↔ R^2*D+R*A+B=0 := by
  have e : v⁻¹ • B+R*(1+v⁻¹ • A)+R^2*(v⁻¹ • D)=R+v⁻¹ • (R^2*D+R*A+B) := by
    simp only [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,smul_add]; abel
  rw [e,eq_comm,add_eq_left,smul_eq_zero]; simp [pos.ne']

end LeanQueueingTheory.Markov.QuasiBirthDeath.Green

import LeanQueueingTheory.Network.ServiceBox

/-! # Occupation and boundary laws of a service flight at fixed population -/
namespace LeanQueueingTheory.Network.ServiceBox
open MeasureTheory Set
open scoped ENNReal
variable {n : ℕ}
variable (v L : Ages n) (j : Fin (n+1))

noncomputable def running (v : Ages n) := Finset.univ.filter fun i => 0 < v i

@[simp] theorem mem_running (i : Fin (n+1)) : i ∈ running v ↔ 0 < v i := by simp [running]

noncomputable def clock (v x : Ages n) : ℝ :=
  if h : (running v).Nonempty then (running v).inf' h (fun i => x i/v i) else 0

@[fun_prop] theorem continuous_clock : Continuous (clock v) := by
  change Continuous fun x => clock v x
  by_cases h : (running v).Nonempty
  · simp only [clock,dif_pos h]
    exact Continuous.finset_inf'_apply h (fun i _ => (continuous_apply i).div_const _)
  · simp [clock,h,continuous_const]

theorem lt_clock (ha : (running v).Nonempty) (x : Ages n) (t : ℝ) :
    t < clock v x ↔ ∀ i, 0 < v i → t < x i/v i := by simp [clock,ha]

theorem clock_travel (ha : (running v).Nonempty) (x : Ages n) (t : ℝ) :
    clock v (travel v x t) = clock v x + t := by
  apply eq_of_forall_lt_iff
  intro s
  rw [← sub_lt_iff_lt_add,lt_clock v ha,lt_clock v ha]
  apply forall_congr' fun i => forall_congr' fun h => ?_
  rw [travel,add_div,mul_div_cancel_left₀ _ h.ne',sub_lt_iff_lt_add]

def reflect (L x : Ages n) : Ages n := L-x

def faceBox (L : Ages n) (j : Fin (n+1)) : Set (Face n) :=
  {y | ∀ i, 0 < y i ∧ y i < L (j.succAbove i)}

theorem measurable_faceBox : MeasurableSet (faceBox L j) := by
  unfold faceBox
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_lt (measurable_const (a := (0:ℝ)))
    (measurable_pi_apply (X := fun _ : Fin n => ℝ) i)).inter
    (measurableSet_lt (measurable_pi_apply i) (measurable_const (a := L (j.succAbove i))))

@[fun_prop] theorem measurable_start : Measurable (start (n := n) j) := by
  change Measurable fun y => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm (0,y)
  fun_prop

noncomputable def flightTime (x : Ages n) := clock v (reflect L x)
noncomputable def entrance (x : Ages n) := travel v x (-clock v x)

@[fun_prop] theorem measurable_flightTime : Measurable (flightTime v L) := by
  unfold flightTime reflect
  exact (continuous_clock v).measurable.comp (measurable_const.sub measurable_id)

@[fun_prop] theorem measurable_entrance : Measurable (entrance v) := by
  unfold entrance travel
  fun_prop

theorem reflect_travel (x : Ages n) (t : ℝ) :
    reflect L (travel v x t) = travel v (reflect L x) (-t) := by
  ext i
  simp only [reflect,travel,Pi.sub_apply]
  ring

theorem exit_time_travel (ha : (running v).Nonempty) (x : Ages n) (t : ℝ) :
    flightTime v L (travel v x t) = flightTime v L x-t := by
  rw [flightTime,reflect_travel,clock_travel v ha,flightTime,sub_eq_add_neg]

theorem entrance_travel (ha : (running v).Nonempty) (x : Ages n) (t : ℝ) :
    entrance v (travel v x t) = entrance v x := by
  ext i
  simp only [entrance,clock_travel v ha,travel]
  ring

theorem clock_start {y : Face n} (hy : y ∈ faceBox L j) (hj : 0 < v j) : clock v (start j y) = 0 := by
  have hj' := (mem_running v j).mpr hj
  rw [clock,dif_pos (show (running v).Nonempty from ⟨j,hj'⟩)]
  apply le_antisymm
  · apply (Finset.inf'_le _ hj').trans
    simp [start]
  · apply Finset.le_inf'
    intro i hi
    apply div_nonneg _ ((mem_running v i).mp hi).le
    obtain rfl | ne := eq_or_ne i j
    · simp [start]
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
      simpa [start] using (hy k).1.le

theorem flight_pos (hp : ∀ i, 0 < L i) (ha : (running v).Nonempty) {y : Face n}
    (hy : y ∈ faceBox L j) : 0 < flightTime v L (start j y) := by
  apply (lt_clock v ha _ _).mpr
  intro i hi
  apply div_pos _ hi
  obtain rfl | ne := eq_or_ne i j
  · simpa [reflect,start] using hp i
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
    simpa [reflect,start] using sub_pos.mpr (hy k).2

theorem tube_iff (hv : ∀ i, 0 ≤ v i) (hj : 0 < v j) (t : ℝ) (y : Face n) :
    (t,y) ∈ tube v L j ↔ y ∈ faceBox L j ∧ t ∈ Ioo 0 (flightTime v L (start j y)) := by
  have ha : (running v).Nonempty := ⟨j,(mem_running v j).mpr hj⟩
  change (0 < t ∧ (∀ i, 0 < y i) ∧ chart v j (t,y) ∈ box L) ↔
    y ∈ faceBox L j ∧ 0 < t ∧ t < clock v (reflect L (start j y))
  rw [lt_clock v ha]
  constructor
  · rintro ⟨ht,hy,hb⟩
    refine ⟨fun i => ⟨hy i,?_⟩,ht,fun i hi => (lt_div_iff₀ hi).mpr ?_⟩
    · have h := (hb (j.succAbove i)).2
      simp only [chart,travel,start,Fin.insertNth_apply_succAbove] at h
      linarith [mul_nonneg (hv (j.succAbove i)) ht.le]
    · have h := (hb i).2
      change start j y i + v i*t < L i at h
      change t*v i < L i - start j y i
      linarith [mul_comm (v i) t]
  · rintro ⟨hy,ht,cap⟩
    refine ⟨ht,fun i => (hy i).1,fun i => ?_⟩
    change 0 < start j y i+v i*t ∧ start j y i+v i*t < L i
    have upper (vi : 0 < v i) := (lt_div_iff₀ vi).mp (cap i vi)
    obtain rfl | ne := eq_or_ne i j
    · have b := upper hj
      simpa [start,reflect,mul_comm] using And.intro (mul_pos hj ht) b
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
      have h := hy k
      change 0 < y k ∧ y k < L (j.succAbove k) at h
      simp only [start,Fin.insertNth_apply_succAbove]
      refine ⟨add_pos_of_pos_of_nonneg h.1 (mul_nonneg (hv _) ht.le),?_⟩
      by_cases vi : 0 < v (j.succAbove k)
      · have b := upper vi
        simp only [reflect,Pi.sub_apply,start,Fin.insertNth_apply_succAbove] at b
        linarith [mul_comm t (v (j.succAbove k))]
      · simp [le_antisymm (le_of_not_gt vi) (hv _),h.2]

end LeanQueueingTheory.Network.ServiceBox

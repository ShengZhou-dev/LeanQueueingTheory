import Mathlib.Data.ENNReal.Operations
import Mathlib.Tactic

/-! # Deterministic min-plus network calculus, textbook §8.3
Time is nonnegative real. Cumulative quantities and bounds take values in the
extended nonnegative reals. Splits are indexed by their two durations so that
infima need never be attained.
-/
namespace LeanQueueingTheory.NetworkCalculus
open scoped NNReal ENNReal

abbrev Curve := ℝ≥0 → ℝ≥0∞

noncomputable def extend (f : Curve) (x : ℝ) : ℝ≥0∞ := if x < 0 then 0 else f x.toNNReal

theorem extend_monotone {f : Curve} (hf : Monotone f) : Monotone (extend f) := by
  intro x y h
  unfold extend
  split_ifs with hx hy hy
  · rfl
  · exact zero_le
  · linarith
  · exact hf (Real.toNNReal_mono h)

noncomputable def conv (f g : Curve) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨅ p : {p : ℝ≥0 × ℝ≥0 // p.1+p.2=t}, f p.val.1 + g p.val.2

theorem conv_le (f g : Curve) (u v : ℝ≥0) : conv f g (u+v) ≤ f u + g v :=
  iInf_le_of_le ⟨(u,v),rfl⟩ le_rfl

theorem le_conv {c : ℝ≥0∞} {f g : Curve} {t : ℝ≥0}
    (h : ∀ u v, u+v=t → c ≤ f u+g v) : c ≤ conv f g t :=
  le_iInf fun p => h _ _ p.property

theorem conv_comm (f g : Curve) : conv f g = conv g f := by
  suffices H : ∀ (a b : Curve) t, conv a b t ≤ conv b a t from
    funext fun t => le_antisymm (H f g t) (H g f t)
  intro a b t
  apply le_conv
  rintro u v rfl
  simpa only [add_comm] using conv_le a b v u

private theorem le_triple {f g h : Curve} {c : ℝ≥0∞} {t : ℝ≥0} :
    c ≤ conv (conv f g) h t ↔ ∀ u v w, u+v+w=t → c ≤ f u + g v + h w := by
  constructor
  · rintro hc u v w rfl
    exact hc.trans ((conv_le _ _ _ _).trans (add_le_add_left (conv_le _ _ _ _) _))
  · intro hc
    apply le_conv
    rintro a w rfl
    apply tsub_le_iff_right.mp
    apply le_conv
    rintro u v rfl
    exact tsub_le_iff_right.mpr (hc u v w rfl)

theorem conv_assoc (f g h : Curve) : conv (conv f g) h = conv f (conv g h) := by
  rw [conv_comm f (conv g h)]
  ext t
  apply le_antisymm
  · apply le_triple.mpr
    rintro v w u rfl
    have he := le_triple.mp (le_refl (conv (conv f g) h (u+v+w))) u v w rfl
    simpa only [add_comm,add_left_comm,add_assoc] using he
  · apply le_triple.mpr
    rintro u v w rfl
    have he := le_triple.mp (le_refl (conv (conv g h) f (v+w+u))) v w u rfl
    simpa only [add_comm,add_left_comm,add_assoc] using he

theorem conv_mono {f g f' g' : Curve} (hf : f ≤ f') (hg : g ≤ g') : conv f g ≤ conv f' g' := by
  intro t
  apply le_conv
  rintro u v rfl
  exact (conv_le ..).trans (add_le_add (hf u) (hg v))

theorem monotone_conv {f g : Curve} (hf : Monotone f) (hg : Monotone g) : Monotone (conv f g) := by
  intro s t h
  apply le_conv
  rintro u v rfl
  by_cases hu : s ≤ u
  · simpa only [add_zero] using (conv_le f g s 0).trans (add_le_add (hf hu) (hg zero_le))
  · have h₁ : u ≤ s := le_of_not_ge hu
    have h₂ : s-u ≤ v := tsub_le_iff_right.mpr (by simpa [add_comm] using h)
    simpa only [add_tsub_cancel_of_le h₁] using
      (conv_le f g u (s-u)).trans (add_le_add_right (hg h₂) _)

noncomputable def deconv (f g : Curve) (t : ℝ≥0) : ℝ≥0∞ := ⨆ u, f (t+u) - g u
noncomputable def vertical (f g : Curve) := ⨆ u, f u - g u
noncomputable def delay (A D : Curve) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨅ u : {u : ℝ≥0 // A t ≤ D (t+u)}, (u.val : ℝ≥0∞)
noncomputable def horizontal (f g : Curve) := ⨆ t, delay f g t

theorem vertical_eq (f g : Curve) : vertical f g = deconv f g 0 := by simp [vertical,deconv]

theorem le_deconv (f g : Curve) (t u : ℝ≥0) : f (t+u) - g u ≤ deconv f g t :=
  le_iSup (fun x => f (t+x) - g x) u

theorem monotone_deconv {f g : Curve} (hf : Monotone f) : Monotone (deconv f g) := by
  intro s t h
  exact iSup_mono fun u => tsub_le_tsub_right (hf (add_le_add_left h u)) _

def Arrival (A α : Curve) : Prop := Monotone α ∧ ∀ u v, A (u+v) ≤ A u + α v

def Service (A D β : Curve) : Prop := Monotone β ∧ β 0 = 0 ∧ conv A β ≤ D

theorem arrival_weaken {A α γ : Curve} (h : Arrival A α) (hm : Monotone γ) (hαγ : α ≤ γ) :
    Arrival A γ := ⟨hm, fun u v => (h.2 u v).trans (add_le_add_right (hαγ v) _)⟩

theorem service_weaken {A D β γ : Curve} (h : Service A D β) (hm : Monotone γ)
    (hz : γ 0 = 0) (hγβ : γ ≤ β) : Service A D γ :=
  ⟨hm, hz, (conv_mono le_rfl hγβ).trans h.2.2⟩

theorem output_bound {A D α β : Curve} (ha : Arrival A α) (hs : Service A D β) (hc : D ≤ A) :
    Arrival D (deconv α β) := by
  refine ⟨monotone_deconv ha.1, fun t v => ?_⟩
  apply tsub_le_iff_right.mp
  apply (le_conv ?_).trans (hs.2.2 t)
  rintro u w rfl
  apply tsub_le_iff_right.mpr
  have h := (hc (u+(w+v))).trans (ha.2 u (w+v))
  have hg := tsub_le_iff_right.mp (le_deconv α β v w)
  calc
    D (u+w+v) ≤ A u + α (w+v) := by simpa only [add_assoc] using h
    _ ≤ A u + (deconv α β v + β w) := by rw [add_comm w v]; gcongr
    _ = _ := by ac_rfl

theorem backlog_bound {A D α β : Curve} (ha : Arrival A α) (hs : Service A D β) (t : ℝ≥0) :
    A t - D t ≤ vertical α β := by
  rw [tsub_le_iff_right,add_comm]
  apply tsub_le_iff_right.mp
  apply (le_conv ?_).trans (hs.2.2 t)
  rintro u v rfl
  apply tsub_le_iff_right.mpr
  have h : α v ≤ vertical α β + β v := tsub_le_iff_right.mp (le_iSup (fun x => α x-β x) v)
  exact (ha.2 u v).trans ((add_le_add_right h (A u)).trans (le_of_eq (by ac_rfl)))

theorem delay_bound {A D α β : Curve} (hm : Monotone A) (ha : Arrival A α)
    (hs : Service A D β) (t : ℝ≥0) : delay A D t ≤ horizontal α β := by
  by_contra! hn
  obtain ⟨δ,hδ,hW⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hn
  have hall (w : ℝ≥0) : α w ≤ β (w+δ) := by
    have hd : delay α β w < (δ : ℝ≥0∞) := lt_of_le_of_lt (le_iSup (delay α β) w) hδ
    obtain ⟨u,hu⟩ := iInf_lt_iff.mp hd
    exact u.property.trans (hs.1 (add_le_add_right (ENNReal.coe_lt_coe.mp hu).le _))
  have hc : A t ≤ D (t+δ) := by
    apply (le_conv ?_).trans (hs.2.2 _)
    intro u v huv
    by_cases hu : t ≤ u
    · exact (hm hu).trans le_self_add
    · have h₀ := le_of_not_ge hu
      have he : u+(t-u) = t := add_tsub_cancel_of_le h₀
      have hh := ha.2 u (t-u)
      rw [he] at hh
      have hz : t-u+δ=v := by
        apply add_left_cancel (a := u)
        rwa [←add_assoc, he, eq_comm]
      exact hh.trans (add_le_add_right (hz ▸ hall (t-u)) _)
  exact (not_lt_of_ge (iInf_le_of_le ⟨δ,hc⟩ le_rfl : delay A D t ≤ δ)) hW

theorem tandem {A D E β γ : Curve} (h : Service A D β) (h' : Service D E γ) :
    Service A E (conv β γ) := by
  refine ⟨monotone_conv h.1 h'.1, ?_, ?_⟩
  · exact le_zero_iff.mp (by simpa [h.2.1,h'.2.1] using conv_le β γ 0 0)
  · rw [←conv_assoc]
    exact (conv_mono h.2.2 le_rfl).trans h'.2.2

theorem aggregate {I : Type*} [Fintype I] (A α : I → Curve) (h : ∀ i, Arrival (A i) (α i)) :
    Arrival (fun t => ∑ i, A i t) (fun t => ∑ i, α i t) := by
  refine ⟨fun _ _ hst => Finset.sum_le_sum fun i _ => (h i).1 hst, fun u v => ?_⟩
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (h i).2 u v

end LeanQueueingTheory.NetworkCalculus

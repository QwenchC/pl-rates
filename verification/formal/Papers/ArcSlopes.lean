import Papers.NoGraph
import Papers.Amplitude
/-! Recover each short-branch angle from a supporting line to the square-root rate. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}
namespace Rates
variable {κ : Param} {d e c b t w a z r m : ℝ} {n : ℕ}

variable {F : ℝ → ℝ}

def Short (κ : Param) (F : ℝ → ℝ) : Prop :=
  ∀ t∈Ioo 0 (root κ 0), F (lowD κ t)=lowR κ t

lemma range_low (h : t∈Ioo 0 (root κ 0)) : lowD κ t∈Ioo 0 (critical κ 0) := by
  refine ⟨lowD_pos κ h.1 h.2.le,?_⟩
  rw [← lowD_end]
  exact lowD_mono κ (Ioo_subset_Icc_self h) (right_mem_Icc.mpr (h.1.trans h.2).le) h.2

lemma lift_low (h : d∈Ioo 0 (critical κ 0)) :
    ∃ t∈Ioo 0 (root κ 0), lowD κ t=d := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := solve_low κ h.1 h.2.le
  refine ⟨t,⟨ht.1,ht.2.lt_of_ne ?_⟩,he⟩
  rintro rfl
  exact h.2.ne (he.symm.trans (lowD_end κ))

lemma amp_low {p l : ℝ} (H : Interior p l) :
    Short (param H) (fun d => Bend.amplitude p l (1+d)) := by
  let κ := param H
  intro t ht
  have hd := range_low ht
  have hu := critical_lt κ (le_refl 0)
  change Bend.amplitude p l (1+lowD κ t)=lowR κ t
  rw [Bend.on_middle H ⟨le_add_of_nonneg_right hd.1.le,add_le_add_right
    (hd.2.trans hu).le _⟩,factor_low κ hd.1 hd.2.le]
  have He := (solve_low κ hd.1 hd.2.le).unique (lowSolve_spec κ hd.1 hd.2.le)
    ⟨⟨ht.1,ht.2.le⟩,rfl⟩
  rw [He]

def Support (κ : Param) (F : ℝ → ℝ) (d c : ℝ) : Prop :=
  d∈Ioo 0 (critical κ 0) ∧ ∀ e∈Ioo 0 (critical κ 0),
    F d+(-κ.p*c)*(e-d)≤F e

lemma contact (h : Short κ F) (ht : t∈Ioo 0 (root κ 0)) :
    Support κ F (lowD κ t) (cos (angle κ 0 t)) := by
  refine ⟨range_low ht,?_⟩
  intro e he
  obtain ⟨v,hv,rfl⟩ := lift_low he
  rw [h _ ht,h _ hv]
  rcases lt_trichotomy t v with h1|h1|h1
  · have hh := (Bend.low_chord κ ht.1.le hv.2.le h1).left
    exact (lt_sub_iff_add_lt'.mp hh).le
  · simp [h1]
  have hh := (Bend.low_chord κ hv.1.le ht.2.le h1).right
  change _ + Bend.lin κ t * _ ≤ _
  linarith

lemma contact_only (h : Short κ F) (ht : t∈Ioo 0 (root κ 0))
    (hs : Support κ F (lowD κ t) c) : c=cos (angle κ 0 t) := by
  let D (u : ℝ) := lowR κ u-(-κ.p*c)*(lowD κ u-lowD κ t)
  have hm : IsLocalMin D t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    have e := hs.2 _ (range_low hu)
    rw [h _ ht,h _ hu] at e
    change D t≤D u
    unfold D;rw [sub_self,mul_zero,sub_zero];linarith
  have hd := (lowR_der κ ht.1 ht.2.le).sub
    (((lowD_der κ ht.1 ht.2.le).sub_const (lowD κ t)).const_mul (-κ.p*c))
  have he := hm.hasDerivAt_eq_zero hd
  change -κ.p*_ * _ - _ = _ at he
  exact (mul_left_cancel₀ (neg_ne_zero.mpr κ.pl_pos.ne') (mul_right_cancel₀
    (lowD'_pos κ ht.1 ht.2.le).ne' (by linarith : -κ.p*c*lowD' κ t=
      -κ.p*cos (angle κ 0 t)*lowD' κ t)))

end Rates

end PL01.Family.RealSigns

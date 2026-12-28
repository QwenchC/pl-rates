import Papers.Recess
/-! Paper III §5. An envelope proof which also works if the last radius lies below
the junction. The two-dimensional tangent bound follows by the mean value theorem. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.TwoQuery.Planar
open Interp
variable {a b p z x y h R r w v t u q k : ℝ} {X Y : ℝ → Space}

variable {V : ℝ} {κ : ℝ → ℝ}


def extra (a R : ℝ) (X : ℝ → Space) (t : ℝ) := cost a t-cost a R-X t 0-1
def room (a R : ℝ) (X : ℝ → Space) (κ : ℝ → ℝ) (t : ℝ) :=
  -(X t 1)-κ t*extra a R X t
def rise (a R v k y : ℝ) := cost a R - cost a v + k*y

structure Front (a R V : ℝ) (X : ℝ → Space) (κ : ℝ → ℝ) : Prop where
  pos : 0<a
  mid : V ∈ Icc 0 R
  cont : ∀ j, ContinuousOn (fun t => X t j) (Icc 0 R)
  rate : ContinuousOn κ (Icc 0 R)
  anti : AntitoneOn κ (Icc 0 R)
  below : ∀ t ∈ Icc 0 V,κ t=κ V
  dx : ∀ t ∈ Ioo 0 R, HasDerivAt (fun t => X t 0) (max t V/a) t
  dy : ∀ t ∈ Ioo 0 R, HasDerivAt (fun t => X t 1) (κ t*(max t V/a)) t
  depth : MonotoneOn (fun t => X t 2) (Icc 0 R)

namespace Front

variable (L : Front a R V X κ)
include L

lemma turn (q : ℝ) (ht : t ∈ Ioo 0 R) :
    HasDerivAt (fun t => X t 1-q*X t 0) ((κ t-q)*(max t V/a)) t := by
  rw [sub_mul]
  exact (L.dy t ht).fun_sub ((L.dx t ht).const_mul q)

lemma tangent (ht : t ∈ Icc 0 R) (hv : v ∈ Icc 0 R) :
    X t 1-X v 1 ≤ κ v*(X t 0-X v 0) := by
  let f := fun t => X t 1-κ v*X t 0
  let f' := fun t => (κ t-κ v)*(max t V/a)
  have hc : ContinuousOn f (Icc 0 R) := (L.cont 1).sub (continuousOn_const.mul (L.cont 0))
  have ha := L.pos
  rcases lt_trichotomy t v with h|h|h
  · obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope f f' h
      (hc.mono (Icc_subset_Icc ht.1 hv.2))
      (fun i hi => L.turn _ (Ioo_subset_Ioo ht.1 hv.2 hi))
    have hp : 0 ≤ f' c := mul_nonneg
      (sub_nonneg.mpr (L.anti ⟨ht.1.trans hc'.1.le,hc'.2.le.trans hv.2⟩ hv hc'.2.le))
      (div_nonneg (le_max_of_le_left (ht.1.trans hc'.1.le)) ha.le)
    rw [eq_div_iff (sub_pos.mpr h).ne'] at he
    have hh := mul_nonneg hp (sub_pos.mpr h).le
    rw [he] at hh
    unfold f at hh
    linarith
  · simp [h]
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope f f' h
    (hc.mono (Icc_subset_Icc hv.1 ht.2))
    (fun i hi => L.turn _ (Ioo_subset_Ioo hv.1 ht.2 hi))
  have hp : f' c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (L.anti hv ⟨hv.1.trans hc'.1.le,hc'.2.le.trans ht.2⟩ hc'.1.le))
    (div_nonneg (le_max_of_le_left (hv.1.trans hc'.1.le)) ha.le)
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  have hh := mul_nonpos_of_nonpos_of_nonneg hp (sub_pos.mpr h).le
  rw [he] at hh
  unfold f at hh
  linarith

lemma slack_cont : ContinuousOn (extra a R X) (Icc 0 R) := by
  exact (((show ContinuousOn (cost a) (Icc 0 R) by unfold cost;fun_prop).sub
    continuousOn_const).sub (L.cont 0)).sub continuousOn_const

lemma slack_deriv (ht : t ∈ Ioo 0 R) :
    HasDerivAt (extra a R X) (t/a-max t V/a) t := by
  have hd : HasDerivAt (cost a) (t/a) t := by
    have he := ((hasDerivAt_id' t).pow 2).div_const (2*a)
    norm_num at he
    convert he using 1 <;> first | rfl | ring
  exact (((hd.sub_const _).fun_sub (L.dx t ht)).sub_const _)

lemma step (ht : t ∈ Icc 0 R) (hv : v ∈ Icc 0 R) (hlt : t < v) :
    ∃ c ∈ Ioo t v, (c/a-max c V/a)*(v-t)=extra a R X v-extra a R X t := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (extra a R X)
    (fun t => t/a-max t V/a) hlt (L.slack_cont.mono (Icc_subset_Icc ht.1 hv.2))
    (fun i hi => L.slack_deriv (Ioo_subset_Ioo ht.1 hv.2 hi))
  exact ⟨c,hc,(eq_div_iff (sub_pos.mpr hlt).ne').mp he⟩

lemma slack_decr : AntitoneOn (extra a R X) (Icc 0 R) := by
  intro t ht v hv h
  rcases h.eq_or_lt with h|h
  · exact h ▸ le_rfl
  obtain ⟨c,_,he⟩ := L.step ht hv h
  apply sub_nonpos.mp
  rw [← he]
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (div_le_div_of_nonneg_right (le_max_left _ _) L.pos.le))
    (sub_pos.mpr h).le

lemma tight (hx : X R=point (-1) 0 0) (hv : v ∈ Icc V R) : extra a R X v=0 := by
  have hz : extra a R X R=0 := by simp [extra,hx,point]
  rcases hv.2.eq_or_lt with h|h
  · rwa [h]
  obtain ⟨c,hc,he⟩ := L.step ⟨L.mid.1.trans hv.1,hv.2⟩ ⟨L.mid.1.trans L.mid.2,le_rfl⟩ h
  rw [max_eq_left (hv.1.trans hc.1.le),hz] at he
  linarith

end Front

end PL01.Family.TwoQuery.Planar

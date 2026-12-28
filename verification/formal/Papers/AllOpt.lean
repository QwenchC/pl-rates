import Papers.AllSteps
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable {L : Frame p ℓ}
namespace Join
variable (j : L.Join t)
include j

omit j in
lemma a_first (L : Frame p ℓ) (t : ℝ) (hx : x≤L.rβ 0) : L.amp t x=(1-x)/x := by
  rw [amp,first_inv L t hx,one_div,inv_div]

lemma a_last (hx : cut ℓ≤x) : L.amp t x=(x-ℓ)/(x-ℓ+p) := by
  have hb := sub_pos.mpr (j.cut_above.trans_le hx)
  rw [amp,j.last_inv hx]
  conv_lhs => arg 2;arg 1;rw [← div_self hb.ne']
  rw [← add_div,one_div,inv_div]

lemma exact_ends (hx : 0<x) (h : x∉Ioo (L.rβ 0) (cut ℓ)) :
    Outer.Exact p ℓ x (L.amp t x) := by
  obtain ⟨z,hz,he,left,right⟩ := Outer.ends L.hp L.hu L.hl L.gap
  have e := (lower_threshold L.hp L.hu L.gap).unique ⟨hz,he⟩ j.lower
  subst z
  rcases le_or_gt x (L.rβ 0) with ha|ha
  · rw [a_first L t ha]
    exact left x ⟨hx,ha⟩
  have hb := le_of_not_gt (fun hb => h ⟨ha,hb⟩)
  rw [j.a_last hb]
  exact right x hb

theorem strict_amp (hx : x∈Ioo (L.rβ 0) (cut ℓ)) :
    (1-x)/x < L.amp t x ∧ (x-ℓ)/(x-ℓ+p) < L.amp t x := by
  have h0 : 0<x := lt_trans (by norm_num : (0:ℝ)<1/2) (L.radial_zero.1.trans hx.1)
  have hb := sub_pos.mpr (max_lt_iff.mp (j.range_bound (Ioo_subset_Icc_self hx)).1).1
  have hl := zero_lt_one.trans (j.middle_gt (Ioo_subset_Icc_self hx))
  have h := j.middle_strict hx
  rw [amp,j.center (Ioo_subset_Icc_self hx)]
  constructor
  · rw [← inv_div,← one_div]
    exact one_div_lt_one_div_of_lt hl h.1
  have e : 1/(1+p/(x-ℓ))=(x-ℓ)/(x-ℓ+p) := by
    conv_lhs => arg 2;arg 1;rw [← div_self hb.ne']
    rw [← add_div,one_div,inv_div]
  rw [← e]
  exact one_div_lt_one_div_of_lt hl h.2

theorem best (hx : x∈Ioo (L.rβ 0) (cut ℓ)) (hm : L.mark t x=1/2)
    (hy : 0<y) (hne : y≠x) {N : ℕ} (hn : 0<N) :
    L.amp t x^(2*N)<L.amp t y^(2*N) := by
  have hv := j.best_inv hx hm hne
  have hk := j.inv_pos hy
  exact pow_lt_pow_left₀ (one_div_lt_one_div_of_lt hk hv)
    (one_div_pos.mpr (hk.trans hv)).le (by omega)
end Join
end Frame
end PL01.Family.PG.Transfer

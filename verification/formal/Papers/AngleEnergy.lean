import Papers.BranchCrest
/-! Energy margin at every positive inverse step in the middle range. -/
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

lemma range_bound (h : x∈Icc (L.rβ 0) (cut ℓ)) :
    max ℓ (1/2)<x ∧ x<1 := by
  have ho := j.lower.1.1
  unfold floorStep at ho
  have ha := le_max_right (1/2:ℝ) ((1+ℓ)/2)
  have hb := le_max_left (1/2:ℝ) ((1+ℓ)/2)
  exact ⟨max_lt (by linarith [L.lt,h.1]) (by linarith [h.1]),h.2.trans_lt (strict_cut L.lt).2⟩

lemma r_energy (h : z∈Icc (0:ℝ) t) :
    (1-L.rβ z)^2+(L.rβ z-ℓ)^2*yR p ℓ z/p ≤ 2*L.rE z := by
  have D := j.spot h
  have hb := j.range_bound (x:=L.rβ z)
    ⟨(j.r_range h).1,(j.r_range h).2.trans j.after.le⟩
  have h1 := (max_lt_iff.mp hb.1).1
  have he : 0<1+ℓ*L.rad z :=
    pos_of_mul_pos_right (D.rb ▸ sub_pos.mpr h1) D.dp.le
  have hv : n ℓ z*L.α z^2 ≤ (1-L.rβ z)^2 := by
    rw [n,α,rβ]
    have eq : (1-(1-L.d z*(L.rad z+z^2)))^2-
        (1-ℓ*z^2)*(L.d z*L.rad z)^2 =
        L.d z^2*z^2*(L.rad z*(1+(1+ℓ*L.rad z))+z^2) := by ring
    apply sub_nonneg.mp
    rw [eq]
    have := D.rad_nn
    positivity
  have hp := L.hp
  field_simp
  linarith only [D.right_energy,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr L.hu.le)]

omit j in
lemma s_energy (L : Frame p ℓ) (z : ℝ) :
    (1-L.sβ z)^2+(L.sβ z-ℓ)^2*L.yS z/p ≤ 2*L.sE z := by
  have hp := L.hp
  have h := mul_nonneg (sub_nonneg.mpr L.hu.le) (sq_nonneg (1-L.sβ z))
  unfold sE
  field_simp
  linarith only [h]

lemma genuine (hx : x∈Ioo (L.rβ 0) (cut ℓ)) (hne : x≠L.rβ t) :
    ∃ E y, Derivative (L.L0 t) x E y ∧ 0<y ∧ L.mark t x=squash y ∧
      (1-x)^2+(x-ℓ)^2*y/p ≤ 2*E := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : x∈Ioo (L.rβ 0) (L.rβ t) := ⟨hx.1,h⟩
    obtain ⟨z,hz,rfl⟩ := j.rr.onto _ (Ioo_subset_Icc_self hh)
    have h0 : 0<z := hz.1.lt_of_ne (by intro e;exact hx.1.ne (congrArg L.rβ e))
    refine ⟨_,_,((j.spot hz).radial_change h0).derive j.rr hh (j.rr.undo hz)
      (left_expr L.rL L.sL),?_,j.mr hz,j.r_energy hz⟩
    exact div_pos (mul_pos (sq_pos_of_pos h0) (sub_pos.mpr L.hu)) (sub_pos.mpr L.gap)
  have hh : x∈Ioo (L.rβ t) (cut ℓ) := ⟨h,hx.2⟩
  obtain ⟨z,hz,rfl⟩ := j.sr.onto _ (Ioo_subset_Icc_self hh)
  have h0 : 0<z := hz.1.lt_of_ne (by
    intro e
    exact hx.2.ne ((congrArg L.sβ e.symm).trans L.line_zero))
  exact ⟨_,_,((j.spot hz).straight_change h0).derive_neg j.sr hh (j.sr.undo hz)
    (j.right_expr j.L_eq),L.ys_pos h0,j.ms ⟨h0,hz.2⟩,s_energy L z⟩
end Join
end Frame
end PL01.Family.PG.Transfer

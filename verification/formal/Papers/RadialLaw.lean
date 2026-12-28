import Papers.RadialJet
/-! Parametric inverse-amplitude derivative and its positive inverse-step speed. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}

structure Change (β L : ℝ → ℝ) (z e y : ℝ) : Prop where
  valid : ∃ b d, HasDerivAt β b z ∧ HasDerivAt L d z ∧ 0<b ∧ 2*e*d=(1-y)*b

namespace Frame
variable {L : Frame p ℓ}
namespace Spot
variable (D : L.Spot z)
include D

lemma br_pos (hz : 0<z) : 0<L.d z^2*n ℓ z*L.speed z/(L.norm z*scale ℓ z) :=
  div_pos (mul_pos (mul_pos (sq_pos_of_pos D.dp) (npos L.lt D.abs)) (D.speed_pos hz))
    (mul_pos D.norm_pos (L.sc hz D.hu))

lemma radial_change (hz : 0<z) :
    Change L.rβ L.rL z (L.rE z) (yR p ℓ z) := by
  refine ⟨_,_,D.br_der hz,D.lr_der hz,D.br_pos hz,?_⟩
  have hp := L.hp
  have hg := sub_pos.mpr L.gap
  have h1 := L.sc hz D.hu
  have h2 := D.norm_pos
  have h3 := npos L.lt D.abs
  have h4 := D.dp
  have he := Radial.energy_eq (h:=L.rad z) (L.balance D.mem)
  unfold rE yR direction speed
  field_simp
  linarith only [he]

lemma rad_hi (hz : 0<z) : 1<L.rL z :=
  lt_add_of_lt_of_nonneg (L.signs hz D.hu).1 (mul_nonneg D.hJ.le D.rad_nn)

lemma strict_step (hz : 0<z) : L.rβ z<1 := by
  unfold rβ
  exact sub_lt_self _ (mul_pos D.dp (add_pos_of_nonneg_of_pos D.rad_nn (sq_pos_of_pos hz)))
end Spot

lemma Join.radial_increasing (j : L.Join t) : StrictMonoOn L.rβ (Icc (0:ℝ) t) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun _ h =>
    (j.spot h).br_cont.continuousWithinAt) ?_
  rw [interior_Icc]
  intro v hv
  have D := j.spot (Ioo_subset_Icc_self hv)
  rw [(D.br_der hv.1).deriv]
  exact D.br_pos hv.1
end Frame
end PL01.Family.PG.Transfer

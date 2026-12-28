import Papers.NettleBase
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {t s u v x : ℝ} {b : Bool}
namespace Slide
variable (H : Y.Good)
include H

lemma slope_mono (hu : u∈Icc Y.x Y.B) (hv : v∈Icc Y.x Y.B) (he : u≤v) :
    (node Y v).k≤(node Y u).k := by
  have hu' := valid H hu
  have hv' := valid H hv
  apply (sq_le_sq₀ hv'.k.le hu'.k.le).mp
  rw [Node.k,Node.k,div_pow,div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hv'.y) (sq_pos_of_pos hu'.y)).mpr
  rw [hu'.y2,hv'.y2]
  change (1-v)^2*(Y.B-u^2)≤(1-u)^2*(Y.B-v^2)
  have hp := add_nonneg
    (mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr (hv.2.trans H.B1.le)))
    (mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr (hu.2.trans H.B1.le)))
  linarith only [mul_nonneg (sub_nonneg.mpr he) hp]

lemma firstSlope (hx : x∈Icc Y.x Y.B) : (atX Y x).k≤Y.k := by
  have he := slope_mono H (left_mem_Icc.mpr H.xB.le) hx hx.1
  rw [Sample.Proper.k]
  have h : (node Y Y.x).k=Y.k := by
    change (1-Y.x)/√(Y.B-Y.x^2)=_
    rw [sq]; rfl
  exact he.trans_eq h

lemma firstWidth (hx : x∈Icc Y.x Y.B) (off : Bool) :
    bill Y.z (Pattern.width (node Y x).k) (Y.row off).R≤bill Y.z Y.W (Y.row off).R := by
  have hh := firstSlope H hx
  rw [Sample.Proper.k] at hh
  apply bill_mono H.z H.W _ (reach_pos one_pos _).le
  apply width_lower H.W
  rw [H.left]
  exact add_le_add_right (pow_le_pow_left₀ (valid H hx).k.le hh 2) _

lemma forward (hu : u∈Icc Y.x Y.B) (hv : v∈Icc Y.x Y.B) (he : u≤v) (off : Bool) :
    bill Y.z (Pattern.width (node Y v).k) (Y.row off).R≤
    bill Y.z (Pattern.width (node Y u).k) (Y.row off).R :=
  bill_mono H.z (width_pos _)
    (reach_anti one_pos (valid H hv).k.le (slope_mono H hu hv he)) (reach_pos one_pos _).le
end Slide

end PL01.Family.TwoQuery.Slate.Motion

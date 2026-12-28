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

lemma formula (x : ℝ) (off : Bool) : (atX Y x).release=
    (node Y x).S (Y.row off)-(node Y x).Released (Y.row off)*x-Y.B := by
  have he : (node Y x).S (Y.row off)=Y.S := by
    have hp : Y.R2=Y.r2+2*Y.e^2*Y.S := (H.frame false).total
    rw [Node.S,radius]
    change (Y.R2-Y.r2)/(2*Y.e^2)=_
    rw [hp,add_sub_cancel_left,mul_div_cancel_left₀ _ (mul_pos two_pos (sq_pos_of_pos H.pos)).ne']
  have hf : (node Y x).J₂ (Y.row off).z=Y.J2 := fixed_fee H x
  rw [Sample.release,Node.Released,hf,Raw.loss_eq H,he,Raw.a_eq]
  change Y.S*(1-x)+x*x-Y.B-(1-x/Y.B)*Y.J2*x/Y.e^2=
    Y.S-(Y.S-x+(1-x/Y.B)*Y.J2/Y.e^2)*x-Y.B
  ring

lemma lesser (hx : x∈Icc Y.x Y.B) (off : Bool) (T : (Y.row off).Root)
    (he : (atX Y x).near≤0) :
    Y.e^2*(atX Y x).release≤(node Y x).room (Y.row off) ((node Y x).paid (Y.row off)) := by
  have hb : (node Y x).τ≤(node Y x).t := by
    rw [Sample.near,Sample.Proper.τ,sub_nonpos] at he
    exact he
  have ht := (valid H hx).step_max T hb hx.2 (H.l.trans_eq (fixed_length H x).symm)
  rw [formula H x off,Node.room]
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (sub_le_sub_left (mul_le_mul_of_nonneg_right ht (H.x0.le.trans hx.1)) _) le_rfl) (sq_nonneg _)
end Slide

end PL01.Family.TwoQuery.Slate.Motion

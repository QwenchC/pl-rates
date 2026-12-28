import Papers.MyrtleParam
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}

namespace LocalParam
variable (H : Y.Good)
include H

lemma startB : (start Y).B Y=Y.B := Raw.inverse H
omit H in
lemma startX (Y : Alpha.Data) : (start Y).x Y=Y.x := sub_zero _
lemma startb : ((start Y).sample Y).b=Y.b := by
  change √((start Y).B Y)=√Y.B
  rw [startB H]
lemma startL : ((start Y).sample Y).l=Y.l := by
  change Y.b*Y.l/((start Y).sample Y).b=Y.l
  rw [startb H,mul_div_cancel_left₀ _ H.b.ne']
lemma startT : ((start Y).sample Y).t=Y.t := by
  change √(((start Y).sample Y).l*((start Y).sample Y).l-1/Y.C)=Y.t
  rw [startL H,← sq,H.l_eq,add_sub_cancel_right,Real.sqrt_sq H.t.le]
lemma startLegal : (start Y).Legal Y := by
  have hh := mul_pos H.b H.beta
  refine ⟨hh,mul_pos H.b H.l0,Ratio.pos hh (mul_le_mul_of_nonneg_left H.l H.b.le),
    (startB H).symm ▸ H.B,?_,?_,?_,?_⟩
  · rw [startL H,← sq,H.l_eq,add_sub_cancel_right];exact sq_pos_of_pos H.t
  · rw [startX];exact H.xs
  · rw [startX,startB H];exact H.xB
  rw [startX,startB H];exact sub_pos.mpr H.side
lemma to_origin (off : Bool) : (start Y).point Y=origin (Y.row off) := by
  have hb : ((start Y).sample Y).β=Y.beta := by
    change Y.b*Y.beta/((start Y).sample Y).b=Y.beta
    rw [startb H,mul_div_cancel_left₀ _ H.b.ne']
  change Node.mk ((start Y).x Y) ((start Y).B Y) ((start Y).sample Y).β
    ((start Y).sample Y).t=Node.mk Y.x Y.B Y.beta Y.t
  rw [startX,startB H,hb,startT H]
end LocalParam

end PL01.Family.TwoQuery.Slate.Motion

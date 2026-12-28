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
variable {R : LocalParam}
namespace LocalParam.Legal
variable (H : Y.Good) (L : R.Legal Y)
include L

lemma t_pos : 0<(R.sample Y).t := Real.sqrt_pos.mpr L.rad
lemma b_pos : 0<(R.sample Y).b := Real.sqrt_pos.mpr L.height
lemma l_pos : 0<(R.sample Y).l := div_pos L.v_pos L.b_pos
lemma beta : 0<(R.sample Y).β := div_pos L.u_pos L.b_pos
lemma back_u : (R.sample Y).b*(R.sample Y).β=R.u := mul_div_cancel₀ _ L.b_pos.ne'
lemma back_v : (R.sample Y).b*(R.sample Y).l=R.v := mul_div_cancel₀ _ L.b_pos.ne'
lemma order (h : R.u≤R.v) : (R.sample Y).β≤(R.sample Y).l :=
  div_le_div_of_nonneg_right h L.b_pos.le
lemma b_sq : (R.sample Y).b^2=R.B Y := Real.sq_sqrt L.height.le
lemma r_sq : Pattern.reach (R.sample Y).b (R.sample Y).β^2=(R.sample Y).r2 := by
  rw [Pattern.reach,div_pow,Real.sq_sqrt (by positivity),L.back_u,L.b_sq,sq]
  rfl
lemma price :
    (R.sample Y).r2/2-Pattern.gap (R.sample Y).b (R.sample Y).l (R.sample Y).β=Raw.q Y := by
  have he := Ratio.price L.b_pos L.l_pos L.beta
  rw [L.r_sq,L.b_sq,L.back_v,L.back_u,← LocalParam.angle,LocalParam.B,
    div_mul_cancel₀ _ L.den.ne'] at he
  exact mul_left_cancel₀ two_ne_zero (mul_right_cancel₀ L.v_pos.ne' he)

include H
lemma good : (R.point Y).Good Y.z :=
  ⟨L.height,by change (R.x Y)^2<R.B Y;rw [sq];exact sub_pos.mp L.side,
   L.room,H.z,L.beta⟩
lemma length : (R.sample Y).l=(R.point Y).l Y.z := by
  have he : (R.point Y).t^2=(R.sample Y).l*(R.sample Y).l-1/Y.C :=
    Real.sq_sqrt L.rad.le
  rw [Node.l,lengthT,he,H.z2,sub_add_cancel,← sq,Real.sqrt_sq L.l_pos.le]
lemma endpoint : (R.sample Y).r2=(R.point Y).r2 := L.r_sq.symm.trans (L.good H).r2

lemma match_q : (R.sample Y).r2/2-(R.point Y).J₂ Y.z=Y.q := by
  rw [Node.J₂,j₂,← L.length H,← Raw.q_eq H]
  exact L.price
lemma proper : (R.sample Y).Proper := by
  refine ⟨L.good H,L.bound.le,L.t_pos,L.length H,L.endpoint H,?_,?_,?_⟩
  · change (Raw.R2 Y-(R.sample Y).r2)/(2*Raw.a Y)=
      (Y.R2-(R.point Y).r2)/(2*Y.e^2)
    rw [Raw.R_eq,L.endpoint H,Raw.a_eq]
  · change (R.sample Y).r2*(1/2)-Raw.q Y=(R.point Y).J₂ Y.z
    rw [Raw.q_eq H]
    linarith [L.match_q H]
  change (R.point Y).r2/2-(R.point Y).J₂ Y.z=Y.q
  rw [← L.endpoint H,L.match_q H]
end LocalParam.Legal

end PL01.Family.TwoQuery.Slate.Motion

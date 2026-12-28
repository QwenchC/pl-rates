import Papers.IrisAngle
import Papers.FlaxMoments
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' P T η D : ℝ}
namespace Delta.Data.Good
variable (H : Y.Good)
include H

lemma cost (hu : u<Y.lin u) : Y.costG u=Y.cos u*sag (Y.wid u) (Y.top u) (Y.endT u) := by
  have hw := H.wid_pos u
  have h₁ := H.top_pos hu
  have h₂ := H.endT_pos u
  rw [Data.costG,compressed_sag hw (by positivity)]

lemma separate (h : u∈Icc (0:ℝ) Y.stop) (hu : u<Y.lin u) (he : 0≤Y.eta u) :
    Y.costG u=Y.eta u^2*Y.factor u := by
  have hw := H.wid_pos u
  have ht := H.endT_pos u
  have ha := H.top_pos hu
  have hd : Y.angleDiv u=zig (Y.wid u) 1 (Y.top u) (Y.endT u) := by
    rw [Data.angleDiv,zig,mul_one,sq]
  have hs := sag_scaled hw ha.le ht.le (mul_one (Y.top u-Y.endT u)).symm hd
    (H.smallArc_lt h hu he)
  have h₁ : Y.eta u=(Y.top u-Y.endT u)*(Y.top u+Y.endT u) := by rw [H.eta_eq];ring
  rw [H.cost hu,hs,H.arrives,h₁,Data.factor,Data.smallArc,Y.return_eq,turnI]
  rw [← sq ((Y.top u-Y.endT u)*Y.angleDiv u)]
  have hp := add_pos ha ht
  field_simp

lemma cos_init : Y.cos Y.x=Y.o := by
  rw [Data.cos,Y.sqy_eq,Y.lin_eq,← H.y2,show Y.B=Y.b^2 from H.b2.symm,sqrt_div (sq_nonneg _),
      Real.sqrt_sq H.y.le,Real.sqrt_sq H.b.le]
  rfl
lemma top_init : Y.top Y.x=Y.tau := by rw [Data.top,Y.lin_eq,H.cos_init];rfl
lemma t_init : Y.endT Y.x=Y.t := by
  rw [Data.endT,Y.lin_eq,Data.energy,add_sub_cancel_left,← sq,Real.sqrt_sq H.t.le]
omit H in
lemma w_init : Y.wid Y.x=Y.w := by
  rw [Data.wid,Y.lin_eq,Data.w,sqrt_div one_pos.le,sqrt_one]
lemma eta_init : Y.eta Y.x=Y.e*Y.height := by
  rw [H.eta_eq,H.top_init,H.t_init,Data.height]
  have h := slide (Y:=Y)
  rw [← mul_assoc,← h]
  ring
lemma height_pos : 0<Y.height := mul_pos H.D (add_pos H.tau H.t)
lemma eta_pos : 0<Y.eta Y.x := by rw [H.eta_init];exact mul_pos H.pos H.height_pos
end Delta.Data.Good
namespace Delta.Data.Solved
variable (H : Y.Solved)
include H
lemma cost_init : Y.costG Y.x=Y.e^2*(Y.o*Y.I) := by
  rw [H.cost (by rw [Y.lin_eq];exact H.xB),H.cos_init,H.top_init,H.t_init,Good.w_init,H.sagA];ring
lemma extra_init : Y.extra Y.x=0 := by
  have he := H.eq0
  rw [Data.extra,H.cost_init,Data.stop,Data.cc]
  unfold Data.res0 at he
  linear_combination Y.e^2*he
end Delta.Data.Solved

end PL01.Family.TwoQuery.Slate

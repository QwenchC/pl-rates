import Papers.MyrtleStart
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

namespace Ratio
variable {b l β u v : ℝ}
def denom (u v : ℝ) := arctan ((v-u)/(1+v*u))+u/(1+u*u)
lemma pos (hu : 0<u) (hv : u≤v) : 0<denom u v := by
  have h := hu.trans_le hv
  have hn : 0≤(v-u)/(1+v*u) := div_nonneg (sub_nonneg.mpr hv) (by positivity)
  exact add_pos_of_nonneg_of_pos (Real.arctan_nonneg.mpr hn) (by positivity)

lemma arc (hu : 0<u) (hv : 0<v) :
    denom u v=Real.arctan v-Real.arctan u+u/(1+u^2) := by
  have he := angle_shift (r:=u) (x:=v) (by positivity)
  rw [denom,mul_comm v u,he,add_sub_cancel_left,sq]
lemma price (hb : 0<b) (hl : 0<l) (ht : 0<β) :
    2*(Pattern.reach b β^2/2-Pattern.gap b l β)*(b*l)=b^2*denom (b*β) (b*l) := by
  have hv : Pattern.reach b β^2=b^2/(1+(b*β)^2) := by
    rw [Pattern.reach,div_pow,Real.sq_sqrt (by positivity)]
  rw [arc (mul_pos hb ht) (mul_pos hb hl),Pattern.gap,sag,Pattern.angle,hv]
  field_simp
  ring
end Ratio

namespace Raw
variable {Y : Alpha.Data} (H : Y.Good)
include H
lemma price : 2*q Y*(Y.b*Y.l)=Y.B*Ratio.denom (Y.b*Y.beta) (Y.b*Y.l) := by
  have hr : Pattern.reach Y.b Y.beta^2=Y.r2 := (H.frame false).rsq
  have h := Ratio.price H.b H.l0 H.beta
  rw [hr,H.b2] at h
  rw [q_eq H,Alpha.Data.q,← H.J2]
  exact h
lemma inverse :
    2*q Y*(Y.b*Y.l)/Ratio.denom (Y.b*Y.beta) (Y.b*Y.l)=Y.B := by
  have hd := Ratio.pos (mul_pos H.b H.beta) (mul_le_mul_of_nonneg_left H.l H.b.le)
  rw [price H,mul_div_cancel_right₀ _ hd.ne']
end Raw

end PL01.Family.TwoQuery.Slate.Motion

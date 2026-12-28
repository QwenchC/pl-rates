import Papers.JuniperPlace
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' η D : ℝ}
namespace Delta.Data.Good
variable (H : Y.Good)
include H

lemma earlyPlace (hu : u∈Icc (0:ℝ) Y.stop) : Y.Place u (√(Y.sqy u)) (Y.touch u) := by
  have h := H.sqy_pos u
  refine ⟨Real.sqrt_pos.mpr h,(hu.2.trans H.bound_S).trans_lt H.S1,?_,?_⟩
  · rw [div_pow,Real.sq_sqrt h.le]
    apply (div_le_div_iff₀ h H.S).mpr
    rw [Data.sqy,Y.cc_eq]
    have hm := H.mon
    have hs := H.less
    unfold Data.mon at hm
    unfold Data.less at hs
    nlinarith only [mul_nonneg hm hu.1,mul_nonneg hs.le (sq_nonneg u)]
  rw [Real.sq_sqrt h.le,Data.sqy,Data.touch]
  ring

lemma stopAngle : Y.ang2 Y.stop=(1-Y.stop)/Y.S := by
  have hs := H.S
  have hm := H.bound_S.trans_lt H.S1
  have hy : Y.sqy Y.stop=Y.S*(1-Y.stop) := by
    rw [Data.sqy,Data.stop];ring
  rw [Data.ang2,hy]
  have hc := sub_pos.mpr hm
  field_simp
lemma pastStop : 1+(1-Y.stop)/Y.S<Y.energy := by
  have ht := H.reach
  rw [Data.reach,Y.r_inv] at ht
  rw [Data.stop,Y.cc_eq]
  linarith
lemma lateShape (hu : u∈Icc Y.stop Y.S) : 0<Y.S*(1-u) :=
  mul_pos H.S (sub_pos.mpr (hu.2.trans_lt H.S1))
lemma lateSlope (hu : u∈Icc Y.stop Y.S) :
    ((1-u)/√(Y.S*(1-u)))^2=(1-u)/Y.S := by
  have hs := H.S
  have hi := sub_pos.mpr (hu.2.trans_lt H.S1)
  rw [div_pow,Real.sq_sqrt (H.lateShape hu).le];field_simp
lemma latePlace (hu : u∈Icc Y.stop Y.S) :
    Y.Place u (√(Y.S*(1-u))) (Y.S-u) := by
  have h := H.lateShape hu
  refine ⟨Real.sqrt_pos.mpr h,hu.2.trans_lt H.S1,?_,?_⟩
  · rw [H.lateSlope hu]
    exact div_le_div_of_nonneg_right (sub_le_self _ (H.start_pos.le.trans hu.1)) H.S.le
  rw [Real.sq_sqrt h.le];ring
end Delta.Data.Good

end PL01.Family.TwoQuery.Slate

import Papers.IrisDomain
import Papers.FlaxArc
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

lemma cos_sq (u : ℝ) : Y.cos u^2=Y.sqy u/Y.lin u := sq_sqrt (Real.sqrt_pos.mp (H.cos_pos u)).le
lemma top_pos (hu : u<Y.lin u) : 0<Y.top u :=
  div_pos (sub_pos.mpr ((div_lt_one (H.lin_pos u)).mpr hu)) (H.cos_pos u)
lemma wid_one (hu : u∈Icc (0:ℝ) Y.stop) : Y.wid u<1 := by
  have h := (H.lin_side hu).trans_lt H.S1
  have h₁ : 1<1/Y.lin u := (one_lt_div (H.lin_pos u)).mpr h
  have h₂ := one_div_lt_one_div_of_lt one_pos (h₁.trans (lt_add_of_pos_right _ (one_div_pos.mpr H.C)))
  rw [← H.wid_sq,div_one] at h₂
  nlinarith
lemma top_one (h : u∈Icc (0:ℝ) Y.stop) (hu : u<Y.lin u) : Y.top u≤1 := by
  have hu' := hu.trans ((H.lin_side h).trans_lt H.S1)
  have hb := H.lin_pos u
  have hm : u+u*Y.lin u≤2*Y.lin u := by
    linarith [mul_le_mul_of_nonneg_right hu'.le hb.le]
  have hn : (1-u/Y.lin u)^2≤Y.cos u^2 := by
    rw [H.cos_sq,Y.sqy_eq]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hm h.1]
  rw [Data.top,div_le_one (H.cos_pos u)]
  nlinarith [H.cos_pos u]
lemma axis_eq (u : ℝ) : 1/Y.lin u+Y.top u^2=1+Y.ang2 u := by
  have hb := H.lin_pos u
  have hc := H.sqy_pos u
  rw [Data.top,div_pow,H.cos_sq,Data.ang2]
  field_simp
  rw [Y.sqy_eq]
  ring
lemma eta_eq (u : ℝ) : Y.eta u=Y.top u^2-Y.endT u^2 := by
  rw [Data.eta,← H.axis_eq,H.endT_sq]; ring
lemma orderT (hu : u<Y.lin u) (he : 0≤Y.eta u) : Y.endT u≤Y.top u := by
  rw [H.eta_eq] at he
  nlinarith [H.top_pos hu,H.endT_pos u]

lemma smallArc_lt (h : u∈Icc (0:ℝ) Y.stop) (hu : u<Y.lin u) (he : 0≤Y.eta u) :
    |Y.smallArc u|<1 := by
  have hw := H.wid_pos u
  have ht := H.endT_pos u
  have hh := H.top_pos hu
  have hd : 0<Y.angleDiv u := by unfold Data.angleDiv;positivity
  have hd' : Y.angleDiv u<1 := by
    exact (div_lt_one (by positivity : 0<1+Y.wid u*Y.wid u*Y.top u*Y.endT u)).mpr
      ((H.wid_one h).trans (lt_add_of_pos_right _ (by positivity)))
  rw [Data.smallArc,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (H.orderT hu he)) hd.le)]
  exact (mul_le_of_le_one_left hd.le (by linarith [H.top_one h hu])).trans_lt hd'
end Delta.Data.Good

end PL01.Family.TwoQuery.Slate

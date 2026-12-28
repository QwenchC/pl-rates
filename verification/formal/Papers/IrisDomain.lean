import Papers.IrisData
import Papers.FlaxBase
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' P T η D : ℝ}
namespace Delta.Data
variable (Y : Data)

lemma sqy_eq (u : ℝ) : Y.sqy u=Y.lin u-u^2 := by rw [sqy,lin];ring
lemma lin_eq : Y.lin Y.x=Y.B := by rw [lin,cc,S];ring
lemma return_eq : 1/(Y.energy+1/Y.C)=Y.r2 := by rw [Y.r_eq,energy];ring
lemma r_inv : 1/Y.r2=Y.energy+1/Y.C := by rw [← Y.return_eq,one_div_one_div]
end Delta.Data
namespace Delta.Data.Good
variable (H : Y.Good)
include H

lemma spread : Y.x<Y.stop := by rw [stop,Y.cc_eq];exact sub_pos.mp H.across
lemma bound_pos : 0<Y.bound := sub_pos.mpr H.spread
lemma start_pos : 0<Y.stop := H.x.trans H.spread
lemma bound_S : Y.stop≤Y.S := by
  have h := H.mon
  rw [stop,Y.cc_eq];unfold Data.mon at h;linarith
lemma xmem : Y.x∈Ioo (0:ℝ) Y.stop := ⟨H.x,H.spread⟩

lemma sqy_pos (u : ℝ) : 0<Y.sqy u := by
  have h := H.disc
  rw [Data.sqy,Y.cc_eq]
  unfold Data.disc at h
  nlinarith [sq_nonneg (u-Y.c/2)]
lemma lin_pos (u : ℝ) : 0<Y.lin u := by
  have h := H.sqy_pos u
  rw [Y.sqy_eq] at h
  nlinarith
lemma lin_side (hu : u∈Icc (0:ℝ) Y.stop) : Y.lin u≤Y.S := by
  have h := hu.2
  have hs := H.bound_S
  unfold Data.stop at h hs
  unfold Data.lin
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.1)
lemma cos_pos (u : ℝ) : 0<Y.cos u := Real.sqrt_pos.mpr (div_pos (H.sqy_pos u) (H.lin_pos u))
lemma endT_pos (u : ℝ) : 0<Y.endT u := by
  have h := H.low
  have hi := H.disc
  unfold Data.low at h
  unfold Data.disc at hi
  have hb : 0<Y.S-Y.c*Y.c*(1/8) := by nlinarith
  have hd : Y.S-Y.c*Y.c*(1/8)≤Y.lin u := by
    rw [Data.lin,Y.cc_eq];nlinarith [sq_nonneg (4*u-Y.c)]
  exact Real.sqrt_pos.mpr (sub_pos.mpr ((one_div_le_one_div_of_le hb hd).trans_lt (sub_pos.mp h)))
lemma wid_pos (u : ℝ) : 0<Y.wid u :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (add_pos (one_div_pos.mpr (H.lin_pos u)) (one_div_pos.mpr H.C)))
lemma wid_sq (u : ℝ) : Y.wid u^2=1/(1/Y.lin u+1/Y.C) := by
  rw [Data.wid,div_pow,one_pow,sq_sqrt (Real.sqrt_pos.mp (one_div_pos.mp (H.wid_pos u))).le]
lemma endT_sq (u : ℝ) : Y.endT u^2=Y.energy-1/Y.lin u :=
  sq_sqrt (Real.sqrt_pos.mp (H.endT_pos u)).le
lemma arrives (u : ℝ) : Pattern.reach (Y.wid u) (Y.endT u)^2=Y.r2 := by
  rw [reach_sq (H.wid_pos u),H.wid_sq,H.endT_sq,one_div_one_div,← Y.return_eq];ring
end Delta.Data.Good

end PL01.Family.TwoQuery.Slate

import Papers.QuartzReduction
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
variable {Y : Arc}
namespace Arc.Good
variable (H : Y.Good)
include H

lemma alpha_fee : Y.row.R2/2-Pattern.gap 1 Y.row.L Y.row.α=
    (arctan Y.row.L/2-mu Y.row.α)/Y.row.L := by
  have hl := H.eL
  have h : Y.row.R2=Pattern.reach 1 Y.row.α^2 := end₀.symm
  rw [Pattern.gap,sag,Pattern.angle,one_mul,one_mul,one_mul,mu,h,reach_sq one_pos]
  field_simp
  ring
omit H in
lemma centered (S : Y.Small) :
    Y.fixed=Y.c-mu Y.row.α-arctan (Y.e*Y.B)/2 := by
  have he : Y.row.α=Y.e*Y.U := rfl
  rw [he,mu_tail S.alpha,Arc.fixed,Slate.tail,Arc.R2]
  ring_nf
lemma rotated : arctan Y.row.L=2*Y.c-(arctan (Y.e*Y.B)+arctan Y.stride) := by
  have hv := H.pos
  have hb := H.B
  have hl := H.L0
  have hp : 0<Y.e/Y.L0 := div_pos hv hl
  have ha := angle_shift (x:=Y.e/Y.L0) (r:=Y.e*Y.B) (by positivity)
  rw [H.stride,← ha,show Y.row.L=(Y.e/Y.L0)⁻¹ from (inv_div _ _).symm,
    arctan_inv_of_pos hp,Arc.c,arctan_one]
  ring
omit H in
lemma stride_term (S : Y.Small) :
    arctan Y.stride=Y.e^2*Y.h*(1-Y.stride*Y.stride*realPhi 1 (Y.stride*Y.stride)) := by
  rw [arc_small S.tilt,show Y.e^2*Y.h=Y.stride by rw [Arc.stride,sq],sq Y.stride]
  ring
lemma rebate (S : Y.Small) :
    Y.row.R2/2-Pattern.gap 1 Y.row.L Y.row.α=
      (Y.fixed-arctan Y.stride/2)/Y.row.L := by
  rw [H.alpha_fee,H.rotated,centered S]
  ring
end Arc.Good

end PL01.Family.TwoQuery.Slate.Motion.High

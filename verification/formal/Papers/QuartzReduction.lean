import Papers.QuartzPosition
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

lemma Fpos : 0<Y.F := div_pos H.front H.L0
lemma ratio : Y.F^2*(1+Y.e^6*(Y.V/Y.k)^2)=Y.B^2-Y.e^2*Y.X^2 := by
  have hk := H.k
  have hl := H.L0
  have hb := H.B
  have hy := H.y
  have he : Y.F*Y.L0=Y.y*Y.k := by
    rw [Arc.F,Arc.k,div_mul_cancel₀ _ hl.ne',mul_div_cancel₀ _ hy.ne']
  have hf : Y.F^2*(1+Y.e^6*(Y.V/Y.k)^2)=Y.y^2 := by
    rw [show 1+Y.e^6*(Y.V/Y.k)^2=Y.L0^2/Y.k^2 by rw [H.L0sq];field_simp]
    rw [← mul_div_assoc,← mul_pow,he,mul_pow,mul_div_cancel_right₀ _ (sq_pos_of_pos hk).ne']
  rw [hf,Arc.y,mul_pow,H.o_sq];field_simp
lemma rationalized : Y.F=Y.B+Y.e^2*Y.f := by
  have hk := H.k
  have hf := H.Fpos
  have he := H.front
  have hb := H.B
  have hu : Y.B*Y.y*Y.V/(1-Y.x)=Y.B*(Y.V/Y.k) := by
    rw [Arc.k];field_simp
  have hv : 0<1+Y.e^6*(Y.V/Y.k)^2 := by positivity
  have hg := H.ratio
  rw [Arc.f,hu,← sq Y.X,← sq (Y.B*(Y.V/Y.k)),← sq (Y.V/Y.k),← sq Y.e,
    ← sq (Y.e^2),← sq (Y.e^2*Y.e),show (Y.e^2*Y.e)^2=Y.e^6 by ring]
  have hp := add_pos hf hb
  rw [← mul_div_assoc,← sub_eq_iff_eq_add']
  rw [eq_div_iff (mul_pos hp hv).ne']
  linear_combination (norm:=ring) hg

lemma cor : Y.e^2*Y.cor=1/Y.L0-Y.B := by
  have ht := H.rationalized
  rw [Arc.F] at ht
  have h₀ := H.front
  have hl := H.L0
  rw [Arc.cor]
  field_simp at ht ⊢
  rw [x_eq] at ht ⊢
  linarith
lemma stride : Y.stride=(Y.e/Y.L0-Y.e*Y.B)/(1+Y.e*Y.B*(Y.e/Y.L0)) := by
  rw [Arc.stride,Arc.h,← mul_div_assoc,← mul_assoc,show Y.e*Y.e*Y.e*Y.cor=Y.e*(Y.e^2*Y.cor) by ring,
    H.cor]
  ring_nf
end Arc.Good

end PL01.Family.TwoQuery.Slate.Motion.High

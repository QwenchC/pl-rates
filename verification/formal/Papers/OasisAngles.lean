import Papers.OasisWeights
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {x : ℝ} {v : ℝ → Point Upper.cfg} {Y : Upper.Data}
namespace Upper.Data.Good
variable (H : Y.Good)
include H

omit H in
lemma half : Y.half=π/2 := by rw [Data.half,Data.c,arctan_one];ring
lemma a0A : Pattern.angle Y.row.W (1/Y.row.z) Y.row.s=Y.e*Y.a0A := by
  have he := H.pos
  have hz := H.Z
  have hw := H.W0
  change Y.e*Y.W0*(arctan (Y.e*Y.W0*(1/(Y.e^2*Y.Z)))-
    arctan (Y.e*Y.W0*(Y.e^2*Y.V)))=_
  rw [Data.a0A,half,show Y.e*Y.W0*(1/(Y.e^2*Y.Z))=Y.A⁻¹ by rw [Data.A];field_simp,
    arctan_inv_of_pos (show 0<Y.A by rw [Data.A];positivity),Data.H]
  ring_nf
omit H in
lemma a1A : Pattern.angle Y.row.w Y.row.τ Y.row.t=Y.e^2*Y.a1A := by
  change Y.e^2*Y.W1*(arctan (Y.e^2*Y.W1*Y.tau)-arctan (Y.e^2*Y.W1*(Y.e*Y.T)))=_
  rw [Data.a1A]
  ring_nf
lemma c0A : Pattern.angle 1 Y.row.L Y.row.α=Y.c0A := by
  have he := H.pos
  have hl := H.L0
  change 1*(arctan (1*(Y.L0/Y.e))-arctan (1*(Y.e*Y.U)))=_
  rw [Data.c0A,half,one_mul,one_mul,one_mul,one_mul,
    show Y.L0/Y.e=(Y.e/Y.L0)⁻¹ by rw [inv_div],arctan_inv_of_pos (div_pos he hl)]
lemma c1A : Pattern.angle Y.row.b Y.row.l Y.row.β=Y.e*Y.c1A := by
  have he := H.pos
  have hb := H.B
  have hl := H.L1
  change Y.e*Y.B*(arctan (Y.e*Y.B*(Y.L1/Y.e^2))-arctan (Y.e*Y.B*Y.K))=_
  rw [Data.c1A,half,show Y.e*Y.B*(Y.L1/Y.e^2)=Y.G⁻¹ by rw [Data.G];field_simp,
    arctan_inv_of_pos (show 0<Y.G by rw [Data.G];positivity),Data.J]
  ring_nf
end Upper.Data.Good

end PL01.Family.TwoQuery.Slate

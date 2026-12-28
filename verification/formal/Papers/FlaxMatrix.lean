import Papers.FlaxContact
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {s : ℝ} {V : ℝ → Point Delta.cfg} {Y : Delta.Data}

lemma quad_empty (v h u t : ℝ) : quad v h h u t=0 := by
  rw [quad,same_m₀,same_m₂,m_one_same];ring
namespace Delta.Data.Solved
variable (H : Y.Solved)
include H

lemma g_t : Y.γ*Y.t=Y.e*Y.X*Y.o := by
  rw [Data.γ,div_mul_cancel₀ _ H.t.ne',Data.x]
lemma inv : Y.inv=Y.o*(Y.o-Y.x*Y.t) := by
  rw [H.inv_eq,Data.j,Data.γ]
  have ht := H.t
  have hc := H.C
  field_simp
  ring
lemma mat1 : quad Y.w Y.tau Y.t (Y.y/Y.b^2) (-Y.x/Y.b)=
    Y.e*(Y.m2*((Y.y/Y.B)*(Y.y/Y.B))-Y.m1*((Y.x*(Y.o*2))/Y.B)+Y.m0*(Y.x*Y.x/Y.B)) := by
  rw [quad,H.m2,H.m1,H.m0,H.b2,div_pow (-Y.x),H.b2,Data.o]
  ring
lemma yy : Y.row.yy₁=2*Y.e^2*Y.y^2 := by
  change Ryy Y.γ Y.x Y.y Y.b Y.w Y.t Y.tau Y.β Y.β=_
  rw [Ryy,quad_empty,mul_zero,add_zero,← mul_assoc,H.g_t,H.mat1]
  have h := H.eq3
  rw [Data.res3] at h
  linear_combination (norm:=ring) Y.e^2*h
lemma zz : Y.row.zz₁=Y.e^2*Y.C*Y.inv := by
  change Rzz Y.γ Y.z Y.b Y.w Y.t Y.tau Y.β Y.β=_
  rw [Rzz,same_m₀,zero_div,add_zero,← mul_assoc,H.g_t,H.m2,H.z2,H.inv]
  have h := H.eq2
  rw [Data.res2] at h
  have hc := H.C
  rw [div_eq_iff hc.ne']
  linear_combination (norm:=ring) Y.e^2*Y.o*h
lemma ry : Y.x*Ry Y.x Y.y Y.b Y.w Y.t Y.tau Y.β Y.β/Y.y=Y.e^2*(Y.d-Y.x) := by
  rw [Ry,H.b2,H.m1,H.m0,same_m₀,m_one_same]
  have h := H.eq4
  rw [Data.res4,Data.x] at h
  rw [Data.x]
  have hy := H.y
  have hb := H.b
  have hB := H.B
  field_simp at h ⊢
  linear_combination (norm:=ring) -(Y.e^2)*h
lemma xy : Y.row.xy=Y.e^2*(Y.d+Y.x) := by
  rw [Chart.xy,H.yy]
  change Lyx 0 Y.Kr Y.α Y.W Y.α Y.z+Y.x*(2*Y.e^2*Y.y^2)/Y.y^2+
    Y.x*Ry Y.x Y.y Y.b Y.w Y.t Y.tau Y.β Y.β/Y.y=_
  rw [Lyx,ite_eq_left rfl,H.ry]
  have hy := H.y
  field_simp
  ring
lemma root : Y.row.Root := by
  refine ⟨H.frame,H.leave,H.toGood.mass, H.contact,H.value,?_,?_,H.xy⟩
  · rw [H.yy]
    change Lyy 0 Y.k Y.Kr Y.α Y.W Y.α Y.z+_=2*Y.e^2*Y.y^2
    rw [Lyy,zero_mul,zero_add]
  rw [H.zz]
  change Lzz 0 Y.Kr Y.α Y.W Y.α Y.z+_=Y.e^2*Y.C*Y.inv
  rw [Lzz,zero_mul,zero_add]
end Delta.Data.Solved

end PL01.Family.TwoQuery.Slate

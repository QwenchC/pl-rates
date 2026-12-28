import Papers.FlaxMoments
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {s : ℝ} {V : ℝ → Point Delta.cfg} {Y : Delta.Data}
namespace Delta.Data.Solved
variable (H : Y.Solved)
include H

lemma J_0 : Y.row.J₀=Y.e^2*(Y.o*Y.I) := by
  change j₀ Y.o Y.w Y.tau Y.t Y.b Y.β Y.β=_
  rw [j₀,H.sagA,m_one_same,gap_same];ring
lemma F_2 : Y.row.F₂=Y.e^2*Y.Fr := by
  change f₂ Y.z Y.W Y.Kr Y.α Y.α=_
  rw [f₂,H.sagK,m_one_same,gap_same];ring

lemma contact : Y.row.Contact := by
  refine ⟨?_,?_,H.d,?_,?_,Or.inl (zero_mul _)⟩
  · change Y.r2/2=Y.r2/2-j₂ Y.b Y.β Y.β
    rw [j₂,gap_same,sub_zero]
  · rw [H.J_0]
    change Y.d=Y.S-Y.x+Y.e^2*(Y.o*Y.I)/Y.e^2
    rw [mul_div_cancel_left₀ _ (sq_pos_of_pos H.pos).ne']
    have h := H.eq0
    rw [Data.res0] at h
    linarith
  · change Y.S-Y.d*Y.x-Y.B-f₀ Y.x Y.α Y.α/Y.e^2=0
    rw [Data.S,f₀,gap_same,mul_zero,zero_div];ring
  rw [H.F_2]
  change 0≤Y.R2/2-Y.r2/2-Y.e^2*Y.Fr
  rw [Y.R_eq]
  linarith [mul_nonneg (sq_nonneg Y.e) (show 0≤Y.S-Y.Fr from H.room)]

lemma value : (Y.row.a+Y.row.R2)*Y.row.qU=(2*Y.row.q-Y.row.a*Y.row.C)*Y.row.inv := by
  change (Y.e^2+Y.R2)*(1-Y.x)=(2*(Y.r2/2)-Y.e^2*Y.C)*Y.inv
  rw [Y.R_eq,Data.inv]
  have h := H.eq1
  rw [Data.res1] at h
  rw [Data.x] at h ⊢
  linear_combination (norm:=ring) Y.e^2*h
end Delta.Data.Solved

end PL01.Family.TwoQuery.Slate

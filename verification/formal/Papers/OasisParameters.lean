import Papers.OasisFrame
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

lemma ea : 0<Y.row.a := div_pos H.p H.pos
lemma eb : 0<Y.row.b := mul_pos H.pos H.B
lemma ez : 0<Y.row.z := mul_pos (sq_pos_of_pos H.pos) H.Z
lemma ey : 0<Y.row.y := mul_pos H.pos H.y
lemma el : 0<Y.row.l := div_pos H.L1 (sq_pos_of_pos H.pos)
lemma t_sq : Y.row.l^2=Y.row.t^2+1/Y.row.C := by
  change (Y.L1/Y.e^2)^2=(Y.e*Y.T)^2+1/(Y.e^2*Y.Z)^2
  have he := H.pos
  have hb := H.B
  have hz := H.Z
  rw [div_pow,H.L1sq]
  field_simp
  ring
lemma tail_open : Y.row.β<Y.row.l := by
  change Y.K<Y.L1/Y.e^2
  rw [lt_div_iff₀ (sq_pos_of_pos H.pos)]
  have h : Y.K*(Y.e*Y.e)<1/Y.Z := sub_pos.mp H.tail
  apply (show Y.K*Y.e^2<1/Y.Z by rwa [sq]).trans_le
  apply (sq_le_sq₀ (one_div_pos.mpr H.Z).le H.L1.le).mp
  rw [div_pow,one_pow,H.L1sq]
  exact le_add_of_nonneg_right (by positivity)
lemma subrad : Y.row.r2=1/(1/Y.row.B+Y.row.β^2) := by
  change Y.e^2*Y.r2=1/(1/(Y.e*Y.B)^2+Y.K^2)
  have he := H.pos
  have hb := H.B
  have hz := H.Z
  have hk := H.K
  rw [Data.r2];field_simp
omit H in
lemma large : Y.row.R2=1/(1+Y.row.α^2) := by
  change Y.R2=1/(1+(Y.e*Y.U)^2)
  rw [Data.R2,sq]
lemma loss_pos : 0<Y.row.S :=
  div_pos (mul_pos H.pos (by rw [sq];exact (show 0<Y.R2-Y.e*Y.e*Y.r2 from H.loss))) (mul_pos two_pos H.p)
lemma scale : Y.row.R2=Y.row.r2+2*Y.row.a*Y.row.S := by
  change Y.R2=Y.e^2*Y.r2+2*(Y.p/Y.e)*(Y.e*(Y.R2-Y.e^2*Y.r2)/(2*Y.p))
  have hp := H.p
  have he := H.pos
  field_simp
  ring
lemma frame : Y.row.Frame :=
  ⟨H.ea,H.x0,H.xB,H.unit,H.ey,H.eb,H.ez,rfl,rfl,H.ellipse,H.k_rel,H.o_rel,H.tau_rel,
    mul_pos (sq_pos_of_pos H.pos) H.W1,mul_pos H.pos H.W0,H.wleft,H.wright,
    H.tap,H.beforeT,H.K,mul_pos H.pos H.U,H.el,H.t_sq,H.tail_open.le,H.subrad,large,H.scale⟩

lemma head_open : 0<Y.row.s := mul_pos (sq_pos_of_pos H.pos) H.V
lemma leave : Y.row.Leave := by
  have he := H.pos
  refine ⟨H.head_open.le,(lt_div_iff₀ H.ez).mpr ?_,?_,?_⟩
  · change Y.e^2*Y.V*(Y.e^2*Y.Z)<1
    have h : 0<1-Y.Z*(Y.V*(Y.e*Y.e*(Y.e*Y.e))) := H.start
    linarith
  · change (Y.L0/Y.e)^2=(Y.k/Y.e)^2+(Y.e^2*Y.V)^2
    rw [div_pow,H.L0sq];field_simp
  change Y.e*Y.U≤Y.L0/Y.e
  rw [le_div_iff₀ he]
  have h : 0<Y.L0-Y.U*(Y.e*Y.e) := H.post
  linarith
end Upper.Data.Good

end PL01.Family.TwoQuery.Slate

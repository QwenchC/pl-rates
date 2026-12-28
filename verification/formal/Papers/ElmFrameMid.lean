import Papers.ElmRegular
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
namespace Alpha.Data.Good
variable {Y : Data} (H : Y.Good)
include H

lemma alpha_eq : Y.alpha^2=1/Y.R2-1 := by
  have h := H.alpha
  unfold Data.alpha at h
  exact sq_sqrt (Real.sqrt_pos.mp h).le
lemma alpha_radius : Y.R2=1/(1+Y.alpha^2) := by
  rw [H.alpha_eq,add_sub_cancel,one_div_one_div]
lemma L_eq : Y.L^2=Y.k^2+Y.s^2 := by
  rw [Data.L,sq_sqrt (add_nonneg (mul_pos H.k H.k).le (mul_self_nonneg _))]
  ring
lemma l_eq : Y.l^2=Y.t^2+1/Y.C := by
  rw [Data.l,sq_sqrt (add_nonneg (one_div_pos.mpr H.C).le (mul_self_nonneg _))]
  ring
lemma left : 1/Y.W^2=1+Y.k^2 := by
  have h := H.k
  rw [Data.W,div_pow,one_pow,one_div_one_div,sq_sqrt (by positivity),sq]
lemma right : 1/Y.w^2=1/Y.B+1/Y.C := by
  have hb := H.B
  have hc := H.C
  rw [Data.w,div_pow,one_pow,one_div_one_div,sq_sqrt (by positivity)]
lemma frame (off : Bool) : (Y.row off).Frame := by
  exact ⟨sq_pos_of_pos H.pos,H.x0,H.xB,H.B1,H.y,H.b,H.z,H.b2,H.z2,
    (show Y.B=Y.x^2+Y.y^2 by rw [H.y2];ring),H.cent,rfl,H.angle,H.w,H.W,H.left,H.right,
    H.t,H.tau,H.beta,H.alpha,H.l0,H.l_eq,H.l,by change Y.r2=1/(1/Y.B+Y.beta^2);rw [Data.r2,sq],
    H.alpha_radius,by change Y.R2=Y.r2+2*Y.e^2*Y.S;rw [Data.R2];ring⟩
lemma jump_sq : (Y.x*Y.beta)^2<Y.o^2 := by
  have ht := H.t
  unfold Data.t at ht
  have hs := pos_of_mul_pos_right
    (show 0<Y.z*√(Y.o*Y.o-Y.x*Y.beta*(Y.x*Y.beta)) from
      (div_pos_iff.mp ht).resolve_right (fun h => (mul_pos H.x0 H.beta).not_ge h.1.le) |>.2)
    H.z.le
  rw [sq,sq]
  exact sub_pos.mp (Real.sqrt_pos.mp hs)
lemma t_sq : Y.t^2=(Y.x*Y.beta)^2/(Y.z^2*(Y.o^2-(Y.x*Y.beta)^2)) := by
  have ht := sub_pos.mpr H.jump_sq
  rw [Data.t,div_pow,mul_pow Y.z,← sq Y.o,← sq (Y.x*Y.beta),sq_sqrt ht.le]
lemma jump_clear : Y.γ*Y.l*Y.beta=Y.o^2 := by
  have hx := H.x0
  have ho := H.o
  have ht := H.t
  have hl := H.l0
  have hz := H.z
  have hb := H.beta
  have hc := H.C
  have hp := H.gamma
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  have he : Y.t^2*Y.z^2*(Y.o^2-(Y.x*Y.beta)^2)=(Y.x*Y.beta)^2 := by
    have hd := sub_pos.mpr H.jump_sq
    rw [H.t_sq,mul_assoc,div_mul_cancel₀ _ (mul_pos (sq_pos_of_pos hz) hd).ne']
  rw [Data.γ,mul_pow,mul_pow,H.l_eq,← H.z2]
  field_simp
  linear_combination (norm:=ring) -he
end Alpha.Data.Good

end PL01.Family.TwoQuery.Slate

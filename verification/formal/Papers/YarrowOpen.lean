import Papers.YarrowWitness
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

/-- The raw moment formulas are differentiable even on the side where
the last two endpoints have exchanged order. -/
structure OpenSide (Y : Alpha.Data) : Prop where
  x0 : 0<Y.x
  B : 0<Y.B
  y : 0<Y.y
  C : 0<Y.C
  t : 0<Y.t
  tau : 0<Y.tau
  beta : 0<Y.beta

namespace OpenSide
open Alpha
variable {Y : Alpha.Data} (H : OpenSide Y)
include H

lemma b_pos : 0<Y.b := Real.sqrt_pos.mpr H.B
lemma z_pos : 0<Y.z := Real.sqrt_pos.mpr H.C
lemma o : 0<Y.o := div_pos H.y H.b_pos
lemma w : 0<Y.w := one_div_pos.mpr (Real.sqrt_pos.mpr
  (add_pos (one_div_pos.mpr H.B) (one_div_pos.mpr H.C)))
lemma l0 : 0<Y.l := Real.sqrt_pos.mpr (add_pos (one_div_pos.mpr H.C) (mul_pos H.t H.t))
lemma b2 : Y.b^2=Y.B := Real.sq_sqrt H.B.le
lemma z2 : Y.z^2=Y.C := Real.sq_sqrt H.C.le
lemma gamma : 0<Y.γ := div_pos (mul_pos H.x0 H.o) H.t
lemma l_eq : Y.l^2=Y.t^2+1/Y.C := by
  rw [Data.l,Real.sq_sqrt (add_pos (one_div_pos.mpr H.C) (mul_pos H.t H.t)).le];ring
lemma jump_sq : (Y.x*Y.beta)^2<Y.o^2 := by
  have ht := H.t
  unfold Data.t at ht
  have hs := pos_of_mul_pos_right
    (show 0<Y.z*√(Y.o*Y.o-Y.x*Y.beta*(Y.x*Y.beta)) from
      (div_pos_iff.mp ht).resolve_right (fun h => (mul_pos H.x0 H.beta).not_ge h.1.le) |>.2)
    H.z_pos.le
  rw [sq,sq]
  exact sub_pos.mp (Real.sqrt_pos.mp hs)
lemma t_sq : Y.t^2=(Y.x*Y.beta)^2/(Y.z^2*(Y.o^2-(Y.x*Y.beta)^2)) := by
  have ht := sub_pos.mpr H.jump_sq
  rw [Data.t,div_pow,mul_pow Y.z,← sq Y.o,← sq (Y.x*Y.beta),Real.sq_sqrt ht.le]
lemma jump_clear : Y.γ*Y.l*Y.beta=Y.o^2 := by
  have hx := H.x0
  have ho := H.o
  have ht := H.t
  have hl := H.l0
  have hz := H.z_pos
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

lemma length : lengthT Y.z Y.t=Y.l := by
  rw [lengthT,H.z2,← H.l_eq,Real.sqrt_sq H.l0.le]
end OpenSide

end PL01.Family.TwoQuery.Slate.Boundary

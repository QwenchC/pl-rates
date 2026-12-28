import Papers.OasisParameters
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

lemma g : 0<Y.g := div_pos H.y H.k
lemma gam : 0<Y.gam := div_pos (mul_pos H.X H.o) H.T
lemma g_pos : 0<Y.row.g := mul_pos (sq_pos_of_pos H.pos) H.g
lemma gamma : 0<Y.row.γ := mul_pos (sq_pos_of_pos H.pos) H.gam
lemma iv : 0<Y.iv := by
  have he := H.pos
  have hb := H.B
  have hz := H.Z
  have hv := H.V
  have hg := H.g
  have hγ := H.gam
  rw [Data.iv];positivity
lemma T_sq : Y.T^2= (Y.X*Y.K)^2/(Y.Z^2*(Y.o^2-Y.e^6*(Y.X*Y.K)^2)) := by
  have hw : Y.T=Y.X*Y.K/(Y.Z*√(Y.o^2-Y.e^6*(Y.X*Y.K)^2)) := by
    rw [H.o_sq,Data.T]
    ring_nf
  have hp := H.T
  have ht := H.Z
  have hu := mul_pos H.X H.K
  rw [hw] at hp
  have h₁ := (div_pos_iff.mp hp).resolve_right (fun h => hu.not_ge h.1.le)
  have h₂ := Real.sqrt_pos.mp (pos_of_mul_pos_right h₁.2 ht.le)
  rw [hw,div_pow,mul_pow Y.Z,Real.sq_sqrt h₂.le]
lemma L1_balance : Y.L1*(Y.X*Y.K)=Y.o*Y.T := by
  apply (sq_eq_sq₀ (mul_pos H.L1 (mul_pos H.X H.K)).le (mul_pos H.o H.T).le).mp
  have hh := H.T_sq
  have hz := H.Z
  have ht := H.T
  have hn : Y.o^2-Y.e^6*(Y.X*Y.K)^2≠0 := by
    intro h
    rw [h,mul_zero,div_zero] at hh
    exact (sq_pos_of_pos ht).ne' hh
  rw [mul_pow,mul_pow Y.o,H.L1sq]
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hz.ne') hn)] at hh
  field_simp
  linear_combination (norm:=ring) -hh
lemma jump : Y.row.γ*Y.row.l*Y.row.β=Y.row.o^2 := by
  change Y.e^2*Y.gam*(Y.L1/Y.e^2)*Y.K=Y.o^2
  have he := H.pos
  have ho := H.o
  have ht := H.T
  rw [Data.gam]
  field_simp
  linarith [H.L1_balance]
lemma mass : Y.row.Mass := by
  have he := H.pos
  have hk := H.k
  have ht := H.T
  have hz := H.Z
  refine ⟨.inr ?_,?_,le_rfl,(sub_eq_zero.mpr H.jump.symm).symm,.inl rfl,?_,?_⟩
  · change Y.e^2*Y.g=Y.e*Y.y/(Y.k/Y.e)
    rw [Data.g];field_simp
  · change Y.e^2*Y.gam=Y.x*Y.o/(Y.e*Y.T)
    rw [Data.gam,x_eq];field_simp
  · change Y.iv/Y.e^2=Y.e^2*Y.g*(Y.e^2*Y.V)/(Y.e^2*Y.Z)+Y.e^2*Y.gam/(Y.e^2*Y.Z)^2+0
    rw [Data.iv,add_zero]
    field_simp
  rw [ite_eq_right H.g_pos.ne']
  change Y.e^2*Y.qU=Y.e^2*Y.g*(Y.L0/Y.e)*(Y.e*Y.U)
  rw [Data.g,Data.qU];field_simp
end Upper.Data.Good

end PL01.Family.TwoQuery.Slate

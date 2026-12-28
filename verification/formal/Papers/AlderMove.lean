import Papers.AlderSame
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ h x y u s t c K J : ℝ}
universe e
open Interp
variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {P : E} {r : Profile N} {D H Y : Mat N}

variable {i j n : ℕ} {l : Ix N}

lemma contract (h : Fixed.State F δ) (hd : 0 < δ) (a b : E) :
    ‖tip F a-tip F b‖ ≤ ‖a-b‖ := by
  have hc := h.law.coco (sq_pos_of_pos hd) b a
  rw [show negGrad F b-negGrad F a= -(negGrad F a-negGrad F b) by abel,inner_neg_left,real_inner_comm (a-b)] at hc
  rw [tip,tip,add_sub_add_comm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real]
  linarith only [hc,sq_nonneg ‖negGrad F a-negGrad F b‖]

variable {m : Mix N}
namespace Duel
variable (w : Duel r m F X)
include w

lemma inputs_diff :
    tip F (positions F (m.plus r) r.p.val)-tip F (positions F (m.minus r) r.p.val)=
      (2*m.τ) • m.arm r F+m.diff r F := by
  rw [tip,tip,add_sub_add_comm,w.difference]
  rfl

lemma fees : Supports F := w.law.law.fees (sq_pos_of_pos w.data.dp)
lemma diff_norm : ‖m.diff r F‖ ≤ 2*m.τ*‖m.arm r F‖ := by
  have h := neg_lip F (positions F (m.plus r) r.p.val) (positions F (m.minus r) r.p.val)
  rw [w.difference,norm_smul,Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) w.inputs.τ)] at h
  exact h

lemma diff_sq : ‖m.diff r F‖^2 ≤ 4*m.w r F := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) w.diff_norm 2
  unfold Mix.w
  linarith only [hh]

lemma both :
    fee F (positions F (m.plus r) r.p.val) (positions F (m.minus r) r.p.val)+
    fee F (positions F (m.minus r) r.p.val) (positions F (m.plus r) r.p.val)=
      -(2*m.τ*⟪m.diff r F,m.arm r F⟫)-‖m.diff r F‖^2 := by
  have h : ∀ x y : E, fee F x y+fee F y x= -⟪negGrad F x-negGrad F y,tip F x-tip F y⟫ := by
    intro x y
    simp only [fee,tip,inner_sub_left,inner_sub_right]
    ring
  rw [h,w.inputs_diff]
  change -⟪m.diff r F,_⟫=_
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

lemma side : ⟪m.diff r F,m.arm r F⟫ ≤ 0 := by
  let u (D : Mat N) := positions F D r.p.val
  have hs := w.fees (u (m.plus r)) (u (m.minus r))
  have ht := w.fees (u (m.minus r)) (u (m.plus r))
  unfold u at hs ht
  apply nonpos_of_mul_nonpos_right _ w.inputs.τ
  linarith only [w.both,hs,ht,sq_nonneg ‖m.diff r F‖]

lemma short :
    fee F (positions F (m.plus r) r.p.val) (positions F (m.minus r) r.p.val)+
    fee F (positions F (m.minus r) r.p.val) (positions F (m.plus r) r.p.val) ≤ m.w r F := by
  rw [w.both,Mix.w]
  have h := sq_nonneg ‖m.diff r F+m.τ • m.arm r F‖
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h
  linarith only [h]
end Duel

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin

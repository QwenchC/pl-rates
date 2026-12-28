import Papers.AlderMove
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
variable {m : Mix N}
namespace Duel
variable (w : Duel r m F X)
include w

lemma before : -(10*m.S r F) ≤ ⟪m.diff r F,vectors F (m.minus r) r.p⟫ := by
  let D := m.plus r
  let H := m.minus r
  obtain ⟨i,h⟩ := Nat.exists_eq_succ_of_ne_zero w.data.p_pos.ne'
  have h₀ := first_support F (positions F D r.p.val) (positions F H r.p.val) (positions F D i)
  have he : tip F (positions F H r.p.val)-tip F (positions F D i)=
      (m.c-m.τ) • m.arm r F+vectors F H r.p := by
    change positions F H r.p.val+vectors F H r.p-tip F (positions F D i)=_
    rw [show positions F H r.p.val=_ from w.minus_pos h,add_assoc,add_sub_cancel_left]
  rw [he,show negGrad F (positions F H r.p.val)-negGrad F (positions F D r.p.val)=
    -m.diff r F by rw [Mix.diff,Fair.deltaG,neg_sub];rfl,inner_neg_left,inner_add_right,
    real_inner_smul_right] at h₀
  have hi : i < N := by have := w.data.dual.index;omega
  have h₁ : fee F (positions F D i) (positions F D r.p.val) ≤ 10*m.S r F := by
    rw [h]
    exact (w.small D i hi).trans
      (mul_le_mul_of_nonneg_left (w.toStage.joint_l D H) (by norm_num))
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr w.inputs.c) w.side
  change _ ≤ ⟪_,vectors F H _⟫
  linarith only [h₀,h₁,h₂,w.fees (positions F D i) (positions F H r.p.val),
    w.fees (positions F H r.p.val) (positions F D r.p.val)]

lemma after :
    2*m.τ*m.cross r F (m.minus r)+⟪m.diff r F,vectors F (m.minus r) r.p⟫-
      ⟪m.diff r F,vectors F (m.minus r) r.q⟫ ≤ 10*m.S r F + m.w r F := by
  have h₀ := next_support F (positions F (m.minus r) r.p.val)
    (positions F (m.plus r) r.p.val) (positions F (m.minus r) r.q.val)
  rw [w.inputs_diff,inner_add_right,real_inner_smul_right,
    real_inner_comm (m.diff r F),inner_sub_right] at h₀
  have h₁ : fee F (positions F (m.minus r) r.p.val) (positions F (m.minus r) r.q.val) ≤
      10*m.S r F := by
    rw [w.data.next]
    exact (w.small _ _ w.data.dual.index).trans
      (mul_le_mul_of_nonneg_left (w.toStage.joint_r _ _) (by norm_num))
  rw [Mix.cross,Fair.Duo.inner_cross,w.arm,Fair.grad_eq,Fair.grad_eq]
  linarith only [h₀,h₁,w.fees (positions F (m.plus r) r.p.val)
    (positions F (m.minus r) r.q.val),w.fees (positions F (m.minus r) r.p.val)
    (positions F (m.plus r) r.p.val),w.short]
end Duel

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin

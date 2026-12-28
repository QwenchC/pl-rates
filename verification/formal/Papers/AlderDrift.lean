import Papers.AlderSpread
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

lemma count_nn : 0 ≤ m.count r := by
  apply Finset.sum_nonneg
  intro i _
  have hp := (w.data.prior i).trans_le (w.data.complete.price_up w.data.dp i)
  exact mul_nonneg (div_nonneg hp.le w.data.speed.le) (w.inputs.nonneg i)

lemma deviation (hx : x ∈ Icc (0:ℝ) r.h) :
    ‖r.π₀ F (m.plus r) x-r.π₀ F (m.minus r) x‖ ≤
      r.h*(2*m.τ*‖m.arm r F‖)*m.count r := by
  rw [Profile.π₀,Profile.π₀,evalVec,evalVec,←Finset.sum_sub_distrib,Mix.count,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (w.data.distance i hx).1]
  have h := w.data.distance i hx
  apply (mul_le_mul h.2 (w.gradients i) (norm_nonneg _) (h.1.trans h.2)).trans_eq
  ring

lemma transport (hx : x ∈ Icc (0:ℝ) r.h) :
    ⟪m.diff r F,r.π₀ F (m.minus r) x⟫-⟪m.diff r F,r.π₀ F (m.plus r) x⟫ ≤
      4*r.h*m.count r*m.w r F := by
  rw [←inner_sub_right]
  have hd := w.deviation hx
  rw [norm_sub_rev] at hd
  apply (le_abs_self _).trans
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul w.diff_norm hd (norm_nonneg _) w.norm_nn).trans_eq
  unfold Mix.w
  ring

lemma scaled (i : Ix N) :
    m.τ*|⟪Fair.deltaG F (m.plus r) (m.minus r) i,m.arm r F⟫| ≤
      2*m.D i*m.w r F := by
  have h := (abs_real_inner_le_norm (Fair.deltaG F (m.plus r) (m.minus r) i)
    (m.arm r F)).trans (mul_le_mul_of_nonneg_right (w.gradients i) (norm_nonneg _))
  apply (mul_le_mul_of_nonneg_left h w.inputs.τ.le).trans_eq
  unfold Mix.w
  ring

lemma sum_cross :
    m.τ*(m.cross r F (m.plus r)+m.cross r F (m.minus r)) ≤
      2*m.τ*m.cross r F (m.minus r)+2*m.D r.q*m.w r F := by
  have he : m.cross r F (m.plus r)-m.cross r F (m.minus r)=
      ⟪m.diff r F,m.arm r F⟫-⟪Fair.deltaG F (m.plus r) (m.minus r) r.q,m.arm r F⟫ := by
    rw [Mix.cross,Mix.cross,Fair.Duo.inner_cross,Fair.Duo.inner_cross,w.arm]
    simp only [Mix.diff,Mix.arm,Fair.deltaG,inner_sub_left]
    ring
  have hb := mul_le_mul_of_nonneg_left
    (neg_le_abs ⟪Fair.deltaG F (m.plus r) (m.minus r) r.q,m.arm r F⟫) w.inputs.τ.le
  linarith only [hb,w.scaled r.q,congrArg (m.τ*·) he,
    mul_nonpos_of_nonneg_of_nonpos w.inputs.τ.le w.side]
end Duel

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin

import Papers.PalmHidden
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
namespace Haven
variable (f : Haven E q ε ξ ω R)

def stepVec (k : ℝ) := bend q.x q.m (Hmin q ξ) q.b f.A f.B f.C k
def tax (Y : E) (i r : ℝ) := min (Hmin q ξ) (f.pay Y i r-aff (origin f.A) Y)

include f in
lemma smaller : Hmin q ξ ≤ q.H := by unfold Hmin;linarith only [f.law.xp]

lemma stepT (hk : k ∈ Icc (0:ℝ) (Hmin q ξ)) (hr : r ∈ Icc (0:ℝ) q.R) :
    ⟪f.T r,f.stepVec k⟫ ≤ 0 := by
  refine le_trans ?_ (f.Tmove ⟨hk.1,hk.2.trans f.smaller⟩ hr)
  rw [stepVec,Frame.move,bend,bend,f.Ttri,f.Ttri]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub f.smaller le_rfl)
    (by have := f.h.x;positivity)) _

lemma stepG (hk : k ∈ Icc (0:ℝ) (Hmin q ξ)) (z₀ : q.Root s u y) :
    ⟪f.grad s u y,f.stepVec k⟫ ≤ Hmin q ξ-k := by
  rw [stepVec,bend,f.Gtri]
  obtain ⟨hb,hc,_⟩ := f.grad_size z₀
  linarith only [mul_nonneg hb.1 f.h.b.le,mul_le_of_le_one_left (sub_nonneg.mpr hk.2) hc.2]

lemma push_dot (Y : E) (k : ℝ) : ⟪f.push Y,f.stepVec k⟫=Hmin q ξ/q.x-q.b/q.m := by
  rw [push,inner_sub_left,real_inner_smul_left,real_inner_comm (f.stepVec k) (f.spill Y),stepVec,bend,
    f.pure f.residual,mul_zero,sub_zero]
  exact f.axes.dot _ _ _

lemma push_len (hb : ‖Y-f.A‖ ≤ R) : ‖f.push Y‖^2 ≤ 2/q.x+1/q.m+ω^2 := by
  have hx : ‖f.spill Y‖^2 ≤ R^2 := by
    linarith only [f.pythagoras Y,pow_le_pow_left₀ (norm_nonneg _) hb 2,sq_nonneg ‖f.hidden Y‖]
  have he : ⟪f.speed,f.spill Y⟫=0 := f.pure f.residual _ _ _
  have hu : ‖f.speed‖^2=2/q.x+1/q.m := f.axes.len
  rw [push,norm_sub_sq_real,real_inner_smul_right,he,hu,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs]
  have hm := mul_le_mul_of_nonneg_left hx (sq_nonneg (ω/R))
  rw [←mul_pow _ R,div_mul_cancel₀ _ f.room.pos.ne'] at hm
  linarith only [hm]

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family

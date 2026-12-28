import Papers.GridLoads
import Papers.PlaneTrack
/-! Absorb the unfavorable quadratic term by the distance from the fixed terminal point. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.PlaneTest
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c T K h ε δ r d x y : ℝ} {i j k n : ℕ}
open Ladder (long lat)
namespace Layout
variable (L : Layout a m) (B : Axes E)
namespace Sampled
variable {L : Layout a m} {B : Axes E} {V : ℕ → E} (S : L.Sampled B n ε h V)
include S


lemma spread (hi : i ≤ n) :
    ‖V i‖^2 ≤ 4*h*n*(⟪B.e,V i⟫-h^3*(long L.b n+ε))+
      2*((h^3*(long L.b n+ε))^2+(h^2*lat L.b n)^2) := by
  have hh := S.hp
  let q : ℝ := h*(n-i:ℝ)
  have hq : 0 ≤ q := mul_nonneg hh.le (sub_nonneg.mpr (by exact_mod_cast hi))
  have he : ‖q • B.e+(V n-V i)‖ ≤ q := S.travel i n hi le_rfl
  have h1 := (real_inner_le_norm B.e _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  rw [inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,B.l] at h1
  have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [norm_add_sq_real,norm_smul,B.l,Real.norm_of_nonneg hq,real_inner_smul_left,inner_sub_right] at hs
  have hz : 0 ≤ ⟪B.e,V i⟫-⟪B.e,V n⟫ := by linarith
  have hq' : q ≤ h*n := by unfold q;nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  have ha := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (V n) (V n-V i)) 2
  rw [sub_sub_cancel] at ha
  have h2 : ‖V i‖^2 ≤ 4*h*n*(⟪B.e,V i⟫-⟪B.e,V n⟫)+2*‖V n‖^2 := by
    linarith only [ha,hs,sq_nonneg (‖V n‖-‖V n-V i‖),mul_le_mul_of_nonneg_right hq' hz]
  rwa [S.last,B.first,B.square] at h2

lemma use_wall (hi : i<n) (hd : 0 < L.denom n i h) :
    ⟪B.e,V i⟫+h*L.side n i h*⟪B.f,V i⟫ ≤ h^3*L.center n ε i h := by
  have h0 := mul_le_mul_of_nonneg_right (le_max_left m 0) (sq_nonneg ‖V i‖)
  have he := mul_le_mul_of_nonneg_left (S.spread hi.le) (le_max_right m 0)
  rw [side,center]
  field_simp
  unfold denom
  linarith only [he,h0,S.wall i hi]

lemma velocity (hi : i<n) (p : ℝ) :
    (i+1:ℝ)*(⟪B.e,V (i+1)⟫-⟪B.e,V i⟫)+h*p*(⟪B.f,V (i+1)⟫-⟪B.f,V i⟫) ≤
      h^3 * (p^2/(2*(i+1:ℝ))) := by
  have ht := S.travel i (i+1) (by omega) hi
  push_cast at ht
  rw [add_sub_cancel_left,mul_one] at ht
  have hh := S.hp
  let U := B.vec (i+1) (h*p)
  have hc : ‖U‖ ≤ (i+1)+h^2*p^2/(2*(i+1:ℝ)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [show U=B.vec (i+1) (h*p) from rfl,B.square]
    have he : 2*(i+1:ℝ)*(h^2*p^2/(2*(i+1:ℝ)))=h^2*p^2 := by field_simp
    linarith only [he,sq_nonneg (h^2*p^2/(2*(i+1:ℝ)))]
  have h1 := (real_inner_le_norm U _).trans (mul_le_mul hc ht (norm_nonneg _)
    ((norm_nonneg _).trans hc))
  rw [inner_add_right,real_inner_smul_right,real_inner_comm B.e U] at h1
  unfold U at h1
  rw [B.first,inner_sub_right] at h1
  simp only [Axes.vec,inner_add_left,real_inner_smul_left] at h1
  simp only [div_eq_mul_inv] at h1 ⊢
  linarith only [h1]

end Sampled

end Layout

end PL01.Family.Interp.PlaneTest

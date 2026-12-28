import Papers.Blend
/-! Quadratic bounds in the vertical directions and a global bound on mixed terms. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q θ : ℝ} {Y : E} 
variable {K L : ℝ}
variable {σ ε : ℝ}

def gap (F J : Smooth E) (z : E) := J.f z - F.f z

namespace Matched
variable (D : Matched F J o x p ℓ H Q c σ R Y θ)
include D

lemma gap_cost (z : E) : |gap F J z| ≤ R^2 := by
  unfold gap
  rcases le_or_gt R ‖z-o‖ with h|h
  · rw [(D.same z h).1,sub_self,abs_zero]
    exact sq_nonneg _
  have he := pow_le_pow_left₀ (norm_nonneg _) h.le 2
  exact abs_le.mpr ⟨by linarith [D.pad.upper z,D.jnn z,sq_nonneg R],by linarith [D.pad.nn z,D.other.upper z,sq_nonneg R]⟩

lemma gap_diff (y z : E) : |gap F J z-gap F J y| ≤ 2*R*‖z-y‖ := by
  have hh (w : E) (_ : w ∈ (univ : Set E)) : HasFDerivWithinAt (gap F J)
      (InnerProductSpace.toDual ℝ E (J.g w-F.g w)) univ w := by
    rw [map_sub]
    exact ((J.grad w).hasFDerivAt.sub (F.grad w).hasFDerivAt).hasFDerivWithinAt
  have hb (w : E) (_ : w ∈ (univ : Set E)) :
      ‖InnerProductSpace.toDual ℝ E (J.g w-F.g w)‖ ≤ 2*R := by
    rw [LinearIsometryEquiv.norm_map]
    have h1 : ‖J.g w‖ ≤ ‖w-o‖ := by simpa only [D.other.grad0,sub_zero] using J.lip w o
    rcases le_or_gt R ‖w-o‖ with h|h
    · rw [(D.same w h).2,sub_self,norm_zero];linarith [D.rpos]
    exact (norm_sub_le _ _).trans (by linarith [D.grad_bound w])
  rw [← Real.norm_eq_abs]
  exact (convex_univ (𝕜:=ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le hh hb (mem_univ y) (mem_univ z)

lemma contract (ht : t ∈ Icc (0:ℝ) 1) (y z : E) :
    ‖field F J t z-field F J t y‖ ≤ (1-σ*t)*‖z-y‖ := by
  have h1 := sub_nonneg.mpr ht.2
  unfold field
  rw [add_sub_add_comm,← smul_sub,← smul_sub]
  apply le_trans (norm_add_le _ _)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h1,abs_of_nonneg ht.1]
  linarith only [mul_le_mul_of_nonneg_left (F.lip z y) h1,
    mul_le_mul_of_nonneg_left (D.other.contract z y) ht.1]

lemma lower (ht : t ∈ Icc (0:ℝ) 1) (y z : E) :
    avg F J t y+⟪field F J t y,z-y⟫+(1-t)*ℓ/2*‖z-y‖^2 ≤ avg F J t z := by
  unfold field avg
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left (D.pad.low y z) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (D.other.low y z) ht.1]

lemma higher (ht : t ∈ Icc (0:ℝ) 1) (y z : E) :
    avg F J t z ≤ avg F J t y+⟪field F J t y,z-y⟫+(1-σ*t)/2*‖z-y‖^2 := by
  let G : Regular E (1-σ*t) := ⟨avg F J t,field F J t,avg_grad _ _ _,fun u v => D.contract ht v u⟩
  have h : 0 < 1-σ*t := by nlinarith [D.spos.1,D.spos.2,ht.2]
  have he : avg F J t z-avg F J t y-⟪field F J t y,z-y⟫ ≤ (1-σ*t)/2*‖z-y‖^2 :=
    (abs_le.mp (G.quad h y z)).2
  linarith only [he]
end Matched

end PL01.Family.Ties

import Family.YSaddle
/-! Changing center, length unit and coordinate frame in a smooth PL problem. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w C η z a b d : ℝ} {F G : Smooth E} {x y : E}
namespace View
variable {c : ℝ} (G : Smooth E) (x : E) (hc : 0<c) (A : E ≃ₗᵢ[ℝ] E)

def point (x : E) (c : ℝ) (A : E ≃ₗᵢ[ℝ] E) (u : E) := x+c • A u

omit [CompleteSpace E] in
lemma diff (u v : E) :
    point x c A u-point x c A v=c • A (u-v) := by
  rw [point,point,map_sub,smul_sub]
  abel

omit [CompleteSpace E] in
include hc in
lemma length (u v : E) :
    ‖point x c A u-point x c A v‖=c*‖u-v‖ := by
  rw [diff,norm_smul,Real.norm_eq_abs,abs_of_pos hc,A.norm_map]

omit [CompleteSpace E] in
lemma dual (v w : E) : ⟪A.symm v,w⟫=⟪v,A w⟫ := by
  rw [← A.inner_map_map (A.symm v) w,A.apply_symm_apply]

def model : Smooth E where
  f u := G.f (point x c A u)/c^2
  g u := c⁻¹ • A.symm (G.g (point x c A u))
  grad u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd : HasFDerivAt (point x c A) (c • A.toContinuousLinearEquiv.toContinuousLinearMap) u :=
      (A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.const_smul c).const_add x
    convert (((G.grad (point x c A u)).hasFDerivAt.comp u hd).const_mul ((c^2)⁻¹)) using 1
    all_goals try rfl
    · funext z
      rw [div_eq_inv_mul]
      rfl
    ext v
    simp [dual]
    field_simp
  lip u v := by
    rw [← smul_sub,← map_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),A.symm.norm_map]
    rw [inv_mul_le_iff₀ hc,← length x hc A]
    exact G.lip _ _

variable {G x}
include hc

lemma energy (u : E) : ‖(model G x hc A).g u‖=‖G.g (point x c A u)‖/c := by
  rw [model]
  dsimp only
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),A.symm.norm_map,div_eq_inv_mul]

lemma support (u v : E) (l : ℝ)
    (hl : G.f (point x c A u)+⟪G.g (point x c A u),point x c A v-point x c A u⟫+
      l/2*‖point x c A v-point x c A u‖^2 ≤ G.f (point x c A v)) :
    (model G x hc A).f u+⟪(model G x hc A).g u,v-u⟫+l/2*‖v-u‖^2 ≤
    (model G x hc A).f v := by
  simp only [model,real_inner_smul_left,dual]
  rw [length x hc A,diff,real_inner_smul_right] at hl
  field_simp
  linarith only [hl]

lemma admissible (M : Admissible G p ℓ) (x : E) :
    Admissible (model G x hc A) p ℓ := by
  refine ⟨?_,fun u v => support hc A _ _ _ (M.lower _ _),?_,?_⟩
  · intro u
    rw [energy hc A]
    change 2*p*(G.f (point x c A u)/c^2) ≤ _
    rw [div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (M.pl _) (sq_nonneg c)
  · intro u
    exact div_nonneg (M.nn _) (sq_nonneg _)
  obtain ⟨o,ho⟩ := M.attains
  refine ⟨A.symm (c⁻¹ • (o-x)),?_⟩
  simp only [model,point,A.apply_symm_apply,smul_inv_smul₀ hc.ne',add_sub_cancel,ho,zero_div]

end View
end Relative
end PL01.Family

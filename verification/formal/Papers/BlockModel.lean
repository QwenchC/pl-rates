import Papers.Remainder
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open _root_.PL01.Family.Lift
variable {m n : ℕ} {p ℓ e Q r s h η : ℝ} {D : Smooth Plane} {v U Y : Plane}

namespace Block
variable (K : Block E m n)

variable (H : Valid p ℓ) (D : Smooth Plane)

def model (_H : Valid p ℓ) : Smooth E where
  f x := D.f (project K.J x)+p/2*‖project K.A x‖^2+1/2*‖K.R x‖^2
  g x := K.J (D.g (project K.J x))+K.A (p • project K.A x)+K.R x
  grad x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have dj := (project K.J).hasFDerivAt (x := x)
    have da := (project K.A).hasFDerivAt (x := x)
    have dr := ((hasFDerivAt_id x).sub
      (K.J.toContinuousLinearMap.hasFDerivAt.comp x dj)).sub
      (K.A.toContinuousLinearMap.hasFDerivAt.comp x da)
    have h := (((D.grad _).hasFDerivAt.comp x dj).add
      (da.norm_sq.const_mul (p/2))).add (dr.norm_sq.const_mul (1/2:ℝ))
    convert h using 1
    all_goals try rfl
    ext u
    rw [InnerProductSpace.toDual_apply_apply,inner_add_left,inner_add_left,
      K.Rdual x u,dual,dual,real_inner_smul_left]
    simp [R,inner_sub_left,inner_sub_right]
    ring
  lip x y := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [add_sub_add_comm,add_sub_add_comm,← map_sub,← map_sub,← smul_sub,← K.Rsub,
      K.sum_sq,K.total (x-y),map_sub,map_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    have hp := _H.hp
    have h1 := _H.hp'
    have hs : p^2 ≤ 1 := by nlinarith
    nlinarith only [sq_le_sq' ((neg_nonpos.mpr (norm_nonneg _)).trans (norm_nonneg _))
      (D.lip (project K.J x) (project K.J y)),
      mul_le_mul_of_nonneg_right hs (sq_nonneg ‖project K.A x-project K.A y‖)]

lemma support {κ : ℝ} (hκ : κ ≤ p) (x y : E)
    (f : D.f (project K.J x)+⟪D.g (project K.J x),project K.J y-project K.J x⟫+
      κ/2*‖project K.J y-project K.J x‖^2 ≤ D.f (project K.J y)) :
    (K.model D H).f x+⟪(K.model D H).g x,y-x⟫+κ/2*‖y-x‖^2 ≤ (K.model D H).f y := by
  simp only [model,inner_add_left,dual,real_inner_smul_left,K.Rdual x (y-x),
    K.total (y-x),map_sub,K.Rsub]
  have a := mul_nonneg (sub_nonneg.mpr hκ) (sq_nonneg ‖project K.A y-project K.A x‖)
  have b := mul_nonneg (sub_nonneg.mpr (hκ.trans H.hp')) (sq_nonneg ‖K.R y-K.R x‖)
  rw [inner_sub_right (𝕜:=ℝ) (project K.A x),inner_sub_right (𝕜:=ℝ) (K.R x),
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real,real_inner_comm] at a b
  rw [norm_sub_sq_real (project K.A y),norm_sub_sq_real (K.R y),
    real_inner_comm (project K.A x) (project K.A y),real_inner_comm (K.R x) (K.R y)]
  linarith only [a,b,f]

theorem admissible (a : Admissible D p ℓ) : Admissible (K.model D H) p ℓ := by
  refine ⟨?_,fun x y => K.support H D H.hl' _ _ (a.lower _ _),?_,?_⟩
  · intro x
    simp only [model,K.sum_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    nlinarith only [a.pl (project K.J x),mul_nonneg (sub_nonneg.mpr H.hp') (sq_nonneg ‖K.R x‖)]
  · intro x
    simp only [model]
    have := H.hp
    have := a.nn (project K.J x)
    positivity
  · obtain ⟨x,hx⟩ := a.attains
    exact ⟨K.J x,by simp [model,hx]⟩

end Block

end PL01.Family.Relative.OneQuery.Haar

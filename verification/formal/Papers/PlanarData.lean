import Papers.SaddleEnergy
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open _root_.PL01.Family.Lift
variable {m n : ℕ} {p ℓ e Q r s h η : ℝ} {D : Smooth Plane} {v U Y : Plane}


structure Anchor (D : Smooth Plane) (v Y : Plane) (p ℓ e Q : ℝ) : Prop where
  ad : Admissible D p ℓ
  init : D.f 0=1
  norm : ‖D.g Y‖^2=Q*‖D.g 0‖^2
  noise : ‖v-D.g 0‖=e*‖D.g 0‖
  orth : ⟪D.g Y,v⟫=0
  center : ⟪D.g Y,Y⟫=0
  optimal : D.f Y=Q
  support : ∀ z, D.f Y+⟪D.g Y,z-Y⟫+p/2*‖z-Y‖^2 ≤ D.f z

theorem get_anchor (H : Valid p ℓ) (he : 0≤e) (he' : e<1) (B : Best p ℓ e h) :
    ∃ (D : Smooth Plane) (v : Plane),
      Anchor D v (-(h • v)) p ℓ e (factorSq p ℓ h e) := by
  obtain ⟨F,x,v,η,W,ht⟩ := best_energy H he he' B
  let c := √(F.f x)
  have hc : 0 < c := sqrt_pos.mpr W.start
  have hs : c^2 = F.f x := sq_sqrt W.start.le
  let A := LinearIsometryEquiv.refl ℝ Plane
  let y := -(h • c⁻¹ • v)
  let D := View.model F x hc A
  have hy : View.point x c A y=x-h • v := by
    change x+c • -(h • c⁻¹ • v) = _
    rw [smul_neg,smul_comm c h,smul_inv_smul₀ hc.ne',sub_eq_add_neg]
  have hz : View.point x c A 0=x := by simp [View.point]
  have g0 : D.g 0=c⁻¹ • F.g x := by
    change c⁻¹ • F.g (View.point x c A 0) = _
    rw [hz]
  have gy : D.g y=c⁻¹ • F.g (x-h • v) := by
    change c⁻¹ • F.g (View.point x c A y) = _
    rw [hy]
  have ho : ⟪D.g y,c⁻¹ • v⟫=0 := by
    rw [gy,real_inner_smul_left,real_inner_smul_right,W.orth,mul_zero,mul_zero]
  refine ⟨D,c⁻¹ • v,View.admissible hc A W.ad x,?_,?_,?_,ho,?_,?_,?_⟩
  · change F.f (View.point x c A 0) / c^2=1
    rw [hz,hs,div_self W.start.ne']
  · change ‖D.g y‖^2=_
    rw [gy,g0,norm_smul,norm_smul,mul_pow,mul_pow,ht]
    ring
  · rw [g0,← smul_sub,norm_smul,norm_smul,W.error,mul_left_comm]
  · change ⟪D.g y,-(h • c⁻¹ • v)⟫=0
    rw [inner_neg_right,real_inner_smul_right,ho,mul_zero,neg_zero]
  · change F.f (View.point x c A y) / c^2=_
    rw [hy,hs,W.value,mul_div_cancel_right₀ _ W.start.ne']
  intro z
  apply View.support hc A y z p
  rw [hy]
  exact W.support _

namespace Anchor
variable (L : Anchor D v Y p ℓ e Q)
include L

lemma speed (H : Valid p ℓ) : 0 < ‖D.g 0‖ := by
  have h := L.ad.pl 0
  rw [L.init] at h
  nlinarith [H.hp,norm_nonneg (D.g 0)]

end Anchor

end PL01.Family.Relative.OneQuery.Haar

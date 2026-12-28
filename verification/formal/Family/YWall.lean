import Family.YAngle
/-! A single noisy reading imposing the sharp lower bound on an entire search line. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w C η z a b d : ℝ} {F G : Smooth E} {x y : E}
/-- One admissible function and one reading that work against every real step,
    with a quadratic growth margin on that single line. -/
structure Wall (G : Smooth E) (p ℓ e h R η : ℝ) (x v : E) : Prop where
  ad : Admissible G p ℓ
  start : 0<G.f x
  error : ‖v-G.g x‖=e*‖G.g x‖
  speed : ‖v‖^2=(1-e^2)*‖G.g x‖^2
  energy : ‖G.g x‖^2=2*η*G.f x
  value : G.f (x-h • v)=R*G.f x
  orth : ⟪G.g (x-h • v),v⟫=0
  support : ∀ u : E,G.f (x-h • v)+⟪G.g (x-h • v),u-(x-h • v)⟫+
      p/2*‖u-(x-h • v)‖^2 ≤ G.f u
  line : ∀ t : ℝ,(R+p*η*(1-e^2)*(t-h)^2)*G.f x ≤ G.f (x-t • v)

theorem Touch.wall (J : Touch G p ℓ h (h*e) r e η x y) (he : 0≤e) :
    ∃ v, Wall G p ℓ e h (r^2) η x v := by
  let v := G.g x-(e/r) • G.g y
  have hy (t : ℝ) : x-t • v=
      y+((e*(t-h)/r) • G.g y-(t-h) • G.g x) := by
    calc
      _ = (x-h • G.g x+(h*e/r) • G.g y)+
          ((e*(t-h)/r) • G.g y-(t-h) • G.g x) := by
        unfold v
        simp only [div_eq_mul_inv]
        module
      _ = _ := by rw [← J.update]
  have hr := J.scale
  have heq : x-h • v=y := by simp only [hy h,sub_self,mul_zero,zero_div,zero_smul,add_zero]
  refine ⟨v,J.ad,J.start,?_,?_,J.energy,?_,?_,?_,?_⟩
  · unfold v
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg he hr.le),J.lengths,← mul_assoc,div_mul_cancel₀ _ hr.ne']
  · unfold v
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,J.lengths,
      real_inner_smul_right,real_inner_comm,J.angle]
    field_simp
    ring
  · rw [heq,J.value]
  · rw [heq]
    unfold v
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,J.lengths,J.angle]
    field_simp
    ring
  · rw [heq]
    exact J.strong
  intro t
  rw [hy t]
  apply le_trans _ (J.test _ _)
  exact le_of_eq (by unfold minor;ring)

theorem Aligned.wall {H : Interior p ℓ} (A : Aligned H e h z)
    (he : 0≤e) (he' : e<1) :
    ∃ (G : Smooth Plane) (x v : Plane),
      Wall G p ℓ e h (factorSq p ℓ h e) (energyAt (param H) z) x v := by
  obtain ⟨G,x,y,J⟩ := A.touch he he'
  obtain ⟨v,hv⟩ := J.wall he
  rw [sq_amplitude H.valid he h] at hv
  exact ⟨G,x,v,hv⟩

end Relative
end PL01.Family

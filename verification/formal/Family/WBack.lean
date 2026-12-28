import Family.WTouch
/-! Pull a single strong terminal support back through the lower envelope. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
namespace Center
variable (J : Center G α)
theorem point_support (hl : ℓ ≤ 1) (x y : E)
    (hf : ∀ u, G.f (J.P x)+⟪G.g (J.P x),u-J.P x⟫+
      tilt α ℓ/2*‖u-J.P x‖^2 ≤ G.f u) :
    J.f x+⟪J.g x,y-x⟫+ℓ/2*‖y-x‖^2 ≤ J.f y := by
  let Z := J.P y-J.P x
  let V := J.g y-J.g x
  have he : y-x=Z+α • V := by
    unfold Z V
    rw [smul_sub,← J.center,← J.center]
    abel
  have hv : ‖J.g y‖^2=‖J.g x‖^2+2*⟪J.g x,V⟫+‖V‖^2 := by
    rw [← norm_add_sq_real]
    unfold V
    rw [add_sub_cancel]
  have h := hf (J.P y)
  rw [← J.value,real_inner_smul_left,tilt,mul_div_assoc] at h
  have hd := J.lag.gap
  have ha : G.f (J.P x)/(1-α)+⟪J.g x,Z⟫+
      ℓ/(1-α*ℓ)/2*‖Z‖^2 ≤ G.f (J.P y)/(1-α) := by
    apply le_of_mul_le_mul_left _ hd
    rw [mul_add,mul_add,mul_div_cancel₀ _ hd.ne',mul_div_cancel₀ _ hd.ne']
    unfold Z
    linarith only [h]
  unfold f
  rw [he,inner_add_right,real_inner_smul_right,hv]
  linarith only [ha,rebase J.lag hl Z V]


end Center

def restore (α η : ℝ) := η/(1-α+α*η)

lemma restore_tilt (H : Shift α) (hu : η≤1) :
    restore α (tilt α η)=η := by
  have h1 := H.gap
  have h2 := H.den hu
  have hm : 1-α+α*tilt α η=(1-α)/(1-α*η) := by
    unfold tilt;field_simp;ring
  rw [restore,hm,tilt]
  field_simp

theorem Touch.pull (H : Valid p ℓ) (ha : Shift α)
    (J : Touch G (tilt α p) (tilt α ℓ) (adjusted α h) 0 r C η x y) :
    ∃ (F : Smooth E) (u v : E), Touch F p ℓ h (α*r) r C (restore α η) u v := by
  rcases ha.nn.eq_or_lt with hz|hz
  · refine ⟨G,x,y,?_⟩
    simp only [← hz,zero_mul,restore,sub_zero,add_zero,div_one] 
    simpa [← hz,tilt,adjusted] using J
  have A : Lag α := ⟨hz,ha.lt⟩
  have hg := J.ad.lower
  obtain ⟨K⟩ := center_exists A H hg
  let F := K.lowerModel H hg
  let P := Center.pull (G:=G) (α:=α)
  have hx (u : E) : P u-α • F.g (P u)=u := by
    change P u-α • K.g (P u)=u
    rw [← K.center,sub_sub_cancel]
    exact K.right _
  have hv (u : E) : G.g u=(1-α) • F.g (P u) := by
    rw [← (K.relates H hg).vec,hx]
  have hf (u : E) : G.f u=(1-α)*(F.f (P u)-α/2*‖F.g (P u)‖^2) := by
    rw [← (K.relates H hg).val,hx]
  have hb := ha.gap
  have hl : ‖F.g (P y)‖=r*‖F.g (P x)‖ := by
    have h1 := J.lengths
    rw [hv,hv,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hb,mul_left_comm r] at h1
    exact mul_left_cancel₀ hb.ne' h1
  refine ⟨F,P x,P y,
    ⟨K.back_pl H hg J.ad.pl,K.lower_support (H.hl'.trans H.hp') hg,K.back_nn H hg J.ad.nn,?_⟩,
    ?_,J.scale,?_,?_,hl,?_,?_,?_⟩
  · obtain ⟨o,ho⟩ := J.ad.attains
    refine ⟨P o,?_⟩
    change K.f (Center.pull o)=0
    rw [Center.f,Center.g,K.right,ho,grad_zero G J.ad.nn ho];simp
  · have h1 := J.start
    rw [hf] at h1
    linarith only [pos_of_mul_pos_right h1 hb.le,mul_nonneg hz.le (sq_nonneg ‖F.g (P x)‖)]
  · have he : y=step G (adjusted α h) x := by
      simpa only [zero_div,zero_smul,add_zero,step] using J.update
    rw [mul_div_cancel_right₀ _ J.scale.ne',← (K.relates H hg).step,hx,← he]
    exact (sub_eq_iff_eq_add.mp (hx y))
  · have h1 := J.value
    rw [hf,hf,hl,mul_pow r ‖F.g (P x)‖,mul_left_comm (r^2)] at h1
    linarith only [mul_left_cancel₀ hb.ne' h1]
  · have h1 := J.angle
    rw [hv,hv,real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos hb,mul_pow] at h1
    apply mul_left_cancel₀ (pow_pos hb 2).ne'
    linear_combination h1
  · have h1 := J.energy
    rw [hv,norm_smul,Real.norm_eq_abs,abs_of_pos hb,mul_pow,hf] at h1
    have hp := (ha.range H).hp.trans_le J.fee.1
    have hd : 0<1-α+α*η := by positivity
    unfold restore
    field_simp
    apply mul_left_cancel₀ hb.ne'
    linear_combination h1
  intro u
  exact K.point_support H.hp' _ _ (by rw [show K.P (P y)=y from K.right _];exact J.strong)

end Relative
end PL01.Family

import Family.XDrop
/-! The envelope recovers the required gradient, PL constant and lower curvature. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

namespace Center
variable (J : Center G α)

omit [CompleteSpace E] in
lemma rebase (C : Lag α) (h : ℓ ≤ 1) (Z V : E) :
    ℓ*‖Z+α • V‖^2 ≤ ℓ/(1-α*ℓ)*‖Z‖^2+α*‖V‖^2 := by
  have ha := C.pos
  have hd := C.den h
  have ht := sq_nonneg ‖ℓ • Z-(1-α*ℓ) • V‖
  rw [norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow |1-α*ℓ|,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right] at ht
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos ha,real_inner_smul_right]
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add (1-α*ℓ) _ (α*‖V‖^2),← mul_assoc (1-α*ℓ) (ℓ/(1-α*ℓ)),mul_div_cancel₀ _ hd.ne']
  linarith only [mul_nonneg ha.le ht]

theorem lower_support (hl : ℓ ≤ 1) (hf : Strong G (tilt α ℓ)) (x y : E) :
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
  have h := hf (J.P x) (J.P y)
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

def lowerModel (H : Valid p ℓ) (hf : Strong G (tilt α ℓ)) : Smooth E where
  f := J.f
  g := J.g
  lip := J.lip
  grad := by
    apply grad_of_lower (c:=1/2) (L:=1) (by norm_num) zero_lt_one
    · simpa using J.lip
    intro x v
    have h := J.lower_support (H.hl'.trans H.hp') hf x (x+v)
    rw [add_sub_cancel_left] at h
    linarith only [h,mul_le_mul_of_nonneg_right H.hl (sq_nonneg ‖v‖)]

variable (H : Valid p ℓ) (hf : Strong G (tilt α ℓ))

theorem relates : Relates α (J.lowerModel H hf) G := by
  refine ⟨J.lag,?_,?_⟩
  · intro x
    change G.f (x-α • J.g x)=(1-α)*(G.f (J.P x)/(1-α)+α/2*‖J.g x‖^2-α/2*‖J.g x‖^2)
    rw [← J.center,sub_sub_cancel,add_sub_cancel_right,mul_div_cancel₀ _ J.lag.gap.ne']
  · intro x
    change G.g (x-α • J.g x)=(1-α) • J.g x
    rw [← J.center,sub_sub_cancel,J.value]

theorem back_pl (hg : PL G (tilt α p)) : PL (J.lowerModel H hf) p := by
  intro x
  have hb := J.lag.gap
  have hd := J.lag.den H.hp'
  have h := hg (J.P x)
  rw [← J.value,norm_smul,Real.norm_eq_abs,abs_of_pos hb,tilt] at h
  change 2*p*(G.f (J.P x)/(1-α)+α/2*‖J.g x‖^2) ≤ ‖J.g x‖^2
  field_simp at h ⊢
  linarith only [h]

theorem back_nn (hn : ∀ u, 0 ≤ G.f u) (x : E) : 0 ≤ (J.lowerModel H hf).f x :=
  add_nonneg (div_nonneg (hn _) J.lag.gap.le) (mul_nonneg (half_pos J.lag.pos).le (sq_nonneg _))

end Center
end Relative
end PL01.Family

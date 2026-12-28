import Family.XParameter
/-! Inverse Moreau envelope, including the exact transformed lower curvature. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

variable (J : Inverse F α)

def raised : Smooth E where
  f u := (1-α)*J.f u
  g u := (1-α) • J.g u
  grad u := grad_scale (J.grad u) _
  lip u v := by
    have hr := sub_pos.mpr J.lt
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    refine (mul_le_mul_of_nonneg_left (J.lip u v) hr.le).trans ?_
    rw [← mul_assoc,mul_one_div,div_self hr.ne',one_mul]

theorem raised_relates : Relates α F (raised J) := by
  refine ⟨⟨J.pos,J.lt⟩,?_,?_⟩
  · intro x; change (1-α)*J.f (x-α • F.g x) = _
    rw [J.val_at]
  · intro x; change (1-α) • F.g (J.P (x-α • F.g x)) = _
    rw [J.right]

theorem raised_nn (hn : ∀ x, 0 ≤ F.f x) (x : E) : 0 ≤ (raised J).f x := by
  have h := J.upper x x
  rw [sub_self,norm_zero,zero_pow (by decide : 2≠0),zero_div,add_zero] at h
  exact mul_nonneg (sub_pos.mpr J.lt).le ((hn _).trans h)

theorem raised_pl (H : Valid p ℓ) (hf : PL F p) : PL (raised J) (tilt α p) := by
  intro u
  have C : Lag α := ⟨J.pos,J.lt⟩
  let x := J.P u
  change 2*tilt α p*((1-α)*(F.f x-α/2*‖F.g x‖^2)) ≤ ‖(1-α) • F.g x‖^2
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos C.gap,tilt]
  have ht := C.den H.hp'
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (hf x) (sq_nonneg (1-α))]

theorem raised_strong (hl : ℓ ≤ 1) (hf : Strong F ℓ) : Strong (raised J) (tilt α ℓ) := by
  intro x y
  have C : Lag α := ⟨J.pos,J.lt⟩
  have hd := C.den hl
  have ha := C.pos
  let c := (1-α*ℓ)⁻¹
  have hc : 0 < c := inv_pos.mpr hd
  let v := y-x
  have hlower := hf (J.P x) (J.P x+c • v)
  rw [add_sub_cancel_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hc] at hlower
  have he : J.P x+c • v-y=α • J.g x+(c-1) • v := by
    rw [← J.center]; unfold v; module
  have hu := J.upper y (J.P x+c • v)
  rw [he,norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
     abs_of_pos ha,mul_pow |c-1|,sq_abs,real_inner_smul_right,real_inner_smul_left] at hu
  have hid (X V I : ℝ) :
      c*I+ℓ/2*(c*V)^2-((α*X)^2+2*((c-1)*(α*I))+(c-1)^2*V^2)/(2*α) =
      -α/2*X^2+I+ℓ/(1-α*ℓ)/2*V^2 := by
    unfold c
    field_simp
    ring
  change F.f (J.P x)+c*⟪J.g x,v⟫+_ ≤ _ at hlower
  have hv : J.f x+⟪J.g x,v⟫+ℓ/(1-α*ℓ)/2*‖v‖^2 ≤ J.f y := by
    unfold Inverse.f at hu ⊢
    linarith only [hlower,hu,hid ‖J.g x‖ ‖v‖ ⟪J.g x,v⟫]
  change (1-α)*J.f x+⟪(1-α) • J.g x,v⟫+tilt α ℓ/2*‖v‖^2 ≤ (1-α)*J.f y
  rw [real_inner_smul_left,tilt,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hv C.gap.le]

end Relative
end PL01.Family

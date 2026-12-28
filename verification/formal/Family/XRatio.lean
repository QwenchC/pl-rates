import Family.XBridge
/-! Two-sided comparison for the transformed rate. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

lemma inv_mono (I : Inverse F α) (J : Inverse F β) (hab : α ≤ β) (x : E) :
    I.f x ≤ J.f x := by
  have ht := J.upper x (I.P x)
  rw [I.center,norm_smul,Real.norm_eq_abs,abs_of_pos I.pos] at ht
  apply le_of_mul_le_mul_left _ J.pos
  have ha := I.pos
  have hb := J.pos
  field_simp at ht
  unfold Inverse.f at *
  linarith only [ht,mul_le_mul_of_nonneg_right hab (mul_nonneg ha.le (sq_nonneg ‖I.g x‖))]

lemma inv_order (I : Inverse F α) (J : Inverse F β) (hab : α ≤ β)
    (hn : ∀ u, 0 ≤ F.f u) (x : E) :
    (1-β)*J.f x ≤ (1-α)*I.f x := by
  have h := upper_quad F (I.P x) (J.P x)
  have he : J.P x-(I.P x-F.g (I.P x)) = β • J.g x+(1-α) • I.g x := by
    change J.P x-(I.P x-I.g x) = _
    rw [← J.center,sub_smul,one_smul,← I.center];abel
  rw [he,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos J.pos,abs_of_pos (sub_pos.mpr I.lt)] at h
  have h1 := sq_nonneg ‖(1-β) • J.g x-(1-α) • I.g x‖
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr J.lt),abs_of_pos (sub_pos.mpr I.lt)] at h1
  have h2 : ‖I.g x‖^2 ≤ 2*F.f (I.P x) := F.descent hn _
  change 2*F.f (J.P x) ≤ 2*F.f (I.P x)-‖I.g x‖^2+_ at h
  unfold Inverse.f
  linarith only [mul_le_mul_of_nonneg_left h (sub_pos.mpr J.lt).le,
    mul_nonneg J.pos.le h1,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hab)]

theorem price_mono (C : Lag α) (D : Lag β) (hab : α ≤ β) (H : Valid p ℓ) (h : ℝ) :
    price p ℓ h α ≤ price p ℓ h β := by
  obtain ⟨F,I,x,pl,hf,hn,hx,hv⟩ := price_hit C H h
  obtain ⟨J⟩ := Inverse.exists_inv F D.pos D.lt
  have h1 := (inv_mono I J hab _).trans (price_bound D H J pl hf hn x h)
  rw [hv] at h1
  apply le_of_mul_le_mul_right _ hx
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (price_nn D H h))
  unfold budget
  linarith only [mul_le_mul_of_nonneg_right hab (sq_nonneg ‖F.g x‖)]

theorem price_ratio (C : Lag α) (D : Lag β) (hab : α ≤ β) (H : Valid p ℓ) (h : ℝ) :
    (1-β)^2*price p ℓ h β ≤ (1-α)^2*price p ℓ h α := by
  obtain ⟨F,J,x,pl,hf,hn,hx,hv⟩ := price_hit D H h
  obtain ⟨I⟩ := Inverse.exists_inv F C.pos C.lt
  have h1 := (inv_order I J hab hn _).trans
    (mul_le_mul_of_nonneg_left (price_bound C H I pl hf hn x h) C.gap.le)
  rw [hv] at h1
  have ha : (1-β)*budget F α x ≤ (1-α)*budget F β x := by
    unfold budget
    linarith only [mul_le_mul_of_nonneg_left (F.descent hn x) (sub_nonneg.mpr hab)]
  apply le_of_mul_le_mul_right _ hx
  linarith only [mul_le_mul_of_nonneg_left h1 D.gap.le,
    mul_le_mul_of_nonneg_left ha (mul_nonneg C.gap.le (price_nn C H h))]

end Relative
end PL01.Family

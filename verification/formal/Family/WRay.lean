import Family.WVertical
/-! Extend the explicit two-coordinate penalty to every signed step. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
def penalty (p a b : ℝ) := p^2*(|a|-|b|)^2
def rise (r C η a b : ℝ) := 2*η*r*(b-C*a)

lemma penalty_scaling (p t a b : ℝ) :
    penalty p (t*a) (t*b)=t^2*penalty p a b := by
  rw [penalty,penalty,abs_mul,abs_mul,← mul_sub,mul_pow,sq_abs]
  ring

lemma penalty_unit (H : Valid p ℓ) (a b : ℝ) : penalty p a b ≤ (b-a)^2 := by
  have hp := pow_le_pow_left₀ H.hp.le H.hp' 2
  rw [one_pow] at hp
  have hx := mul_le_of_le_one_left (sq_nonneg (|a|-|b|)) hp
  apply le_trans hx
  have hy := bend_lb (show (1:ℝ)∈Icc (-1) 1 from ⟨by norm_num,le_rfl⟩) a b
  unfold bend at hy
  linarith only [hy]

lemma Floor.reduced (J : Floor p ℓ h w r C η) (H : Valid p ℓ) (a b : ℝ) :
    r^2+rise r C η a b+penalty p a b ≤ minor p r C η a b := by
  have hp : p^2≤p*η := by rw [sq]; exact mul_le_mul_of_nonneg_left J.eta.1 H.hp.le
  exact add_le_add le_rfl (mul_le_mul hp (bend_lb J.co a b) (sq_nonneg _) ((sq_nonneg _).trans hp))

lemma Floor.nonnegative (J : Floor p ℓ h w r C η) (H : Valid p ℓ) (hk : 0≤k) (hv : 0≤v) :
    r^2+rise r C η (k-h) (v-w)+penalty p (k-h) (v-w) ≤ ballCost p ℓ k v := by
  apply (J.reduced H _ _).trans
  rcases hk.eq_or_lt with hz|hz
  · rw [← hz,ballCost,ite_eq_left le_rfl,sub_zero]
    exact J.vertical H hv
  rw [ballCost,ite_eq_right hz.not_ge]
  have hu := J.lower k (v/k) hk (div_nonneg hv hk)
  rwa [mul_div_cancel₀ _ hz.ne'] at hu

lemma extend_ray {q j f : ℝ} (ht : 0<t) (hu : t≤1)
    (hf : (1-h+w)^2≤f) (hq : q≤((v-w)-(k-h))^2)
    (hs : f+t*j+t^2*q≤(1-(h+t*(k-h))+(w+t*(v-w)))^2) :
    f+j+q≤(1-k+v)^2 := by
  apply le_of_mul_le_mul_left _ ht
  have ha := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hu)
  have hb := mul_le_mul_of_nonneg_left hq (mul_nonneg ht.le (sub_nonneg.mpr hu))
  linarith only [ha,hb,hs]

lemma Floor.global (J : Floor p ℓ h w r C η) (H : Valid p ℓ)
    (hh : 0<h) (hw : 0≤w) (hr : ballCost p ℓ h w=r^2) (k : ℝ) (hv : 0≤v) :
    r^2+rise r C η (k-h) (v-w)+penalty p (k-h) (v-w) ≤ ballCost p ℓ k v := by
  rcases le_or_gt 0 k with hk|hk
  · exact J.nonnegative H hk hv
  let t := h/(h-k)
  have h0 := sub_pos.mpr (hk.trans hh)
  have ht : 0<t := div_pos hh h0
  have hu : t≤1 := (div_le_one h0).mpr (by linarith only [hk])
  have hs : h+t*(k-h)=0 := by unfold t;field_simp;ring
  have hv' : 0≤w+t*(v-w) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) hw,mul_nonneg ht.le hv]
  rw [ballCost,ite_eq_left hk.le]
  apply extend_ray ht hu ((ballCost_lower H hw h).trans_eq hr) (penalty_unit H _ _)
  have hy := J.nonnegative H (show 0≤h+t*(k-h) by rw [hs]) hv'
  rw [ballCost,ite_eq_left hs.le,add_sub_cancel_left,add_sub_cancel_left,penalty_scaling,
    show rise r C η (t*(k-h)) (t*(v-w))=t*rise r C η (k-h) (v-w) by unfold rise;ring] at hy
  exact hy

end Relative
end PL01.Family

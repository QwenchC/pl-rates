import Family.XHit
/-! Quadratic extremals, expansion and degenerate cases. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

lemma rescaled_hit (H : Valid p ℓ) (he : 0 ≤ e) (hs : p ≤ s) (hs' : s ≤ 1)
    (ht : |t-1| ≤ e) (h : ℝ) : Hits p ℓ h e ((1-h*t*s)^2) := by
  obtain ⟨G,v,hp,hg,hn,ho,hv,hd⟩ := quad_path H hs hs' (h*t)
  refine ⟨G,v,hp,hg,hn,ho,hv,fun i => ⟨(step_iff G.g he).mpr ?_,(hd i).2.1⟩⟩
  refine ⟨t • G.g (v i),?_,by rw [(hd i).1,step,smul_smul]⟩
  rw [show t • G.g (v i)-G.g (v i)=(t-1) • G.g (v i) by module,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

def amp (h e : ℝ) := |1-h|+|h| * e

lemma radial_bound (hu : 1 ≤ amp h e ∨ p=1) :
    Bound E p ℓ h e ((amp h e)^2) := by
  intro F hp _ hn x y hy
  have hr : ‖y-(x-F.g x)‖ ≤ amp h e*‖F.g x‖ := by
    rw [show y-(x-F.g x)=y-(x-h • F.g x)+(1-h) • F.g x by module]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,amp,add_mul,add_comm]
    exact add_le_add le_rfl hy
  have hu' := upper_quad F x y
  have hr' := pow_le_pow_left₀ (norm_nonneg _) hr 2
  rw [mul_pow] at hr'
  rcases hu with hu|rfl
  · have h0 : 0 ≤ (amp h e)^2-1 := by nlinarith only [hu]
    linarith only [hu',hr',mul_le_mul_of_nonneg_left (F.descent hn x) h0]
  · have h0 : ‖F.g x‖^2=2*F.f x := le_antisymm (F.descent hn x) (by simpa using hp x)
    rw [h0] at hu' hr'
    linarith only [hu',hr']

lemma radial_hit (H : Valid p ℓ) (he : 0 ≤ e) (h : ℝ) :
    Hits p ℓ h e ((amp h e)^2) := by
  unfold amp
  rcases le_or_gt h 0 with hh|hh
  · rw [abs_of_nonpos hh,abs_of_nonneg (by linarith only [hh] : 0≤1-h),
      show 1-h+ -h*e=1-h*(1+e)*1 by ring]
    exact rescaled_hit H he H.hp' le_rfl (by rw [add_sub_cancel_left,abs_of_nonneg he]) h
  rw [abs_of_pos hh]
  rcases le_or_gt h 1 with hm|hm
  · rw [abs_of_nonneg (sub_nonneg.mpr hm),show 1-h+h*e=1-h*(1-e)*1 by ring]
    exact rescaled_hit H he H.hp' le_rfl (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg he]) h
  rw [abs_of_neg (sub_neg.mpr hm),show -(1-h)+h*e= -(1-h*(1+e)*1) by ring,neg_sq]
  exact rescaled_hit H he H.hp' le_rfl (by rw [add_sub_cancel_left,abs_of_nonneg he]) h

end Relative
end PL01.Family

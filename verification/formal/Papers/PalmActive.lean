import Papers.PalmClamp
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
namespace Haven
variable (f : Haven E q ε ξ ω R)

lemma mix_index (hc : c ∈ Icc (0:ℝ) 1) (hi : i ∈ Icc (0:ℝ) 1) :
    1-c*(1-i) ∈ Icc (0:ℝ) 1 ∧ (1-c*(1-i)<1 → i<1) := by
  have hv := sub_nonneg.mpr hi.2
  refine ⟨⟨?_,sub_le_self _ (mul_nonneg hc.1 hv)⟩,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hc.2 hv,hi.1]
  intro h
  exact hi.2.lt_of_ne (fun he => by simp [he] at h)

lemma curvature (hc : c ∈ Icc (0:ℝ) 1) (hi : i ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) q.R) (hs : f.Small (c • V)) :
    0 ≤ ⟪f.w,f.base (l • f.A+V) c i r-f.center⟫+ξ := by
  rw [f.base_eq,add_sub_right_comm,inner_add_right,f.quadratic]
  obtain ⟨⟨hp,hu⟩,_⟩ := mix_index hc hi
  have he := mul_nonneg f.h.ap.le hp
  have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) hr.1)
    (add_nonneg f.h.np.le (mul_nonneg hr.1 f.h.wp2.le))
  linarith only [he,hh,(abs_le.mp hs.w).1]

lemma slopes (s r : ℝ) (Y : E) :
    aff (f.top r) Y-aff (f.top s) Y=
      (s-r)*f.tilt r Y+(s-r)^2*(⟪f.w,Y-f.center⟫+ξ) := by
  rw [f.top_aff,f.top_aff,tilt]
  linear_combination f.toFrame.diff r s Y

lemma contact (l : ℝ) (hc : c ∈ Ioc (0:ℝ) 1) (hs : f.Small (c • V)) :
    ∃ i r, f.Active (f.base (l • f.A+V) c i r) i r := by
  let X := l • f.A+V
  have ht : Continuous f.T := by unfold Frame.T;fun_prop
  have hi := f.continuous_choice X hc.1
  have hv : ContinuousOn (fun r => f.tilt r (f.base X c (f.choice X c r) r)) (Icc 0 q.R) := by
    simp only [tilt,Frame.slope,base,tip,Frame.mix]
    fun_prop
  obtain ⟨r,hr,he,hg⟩ := interval_critical f.h.R.le hv
  have hb := f.active (X:=X) hc.1 hr rfl
  refine ⟨_,r,f.unit X c r,hr,hb.1,fun s hs' => le_trans ?_ hb.2,fun _ => he⟩
  rw [←sub_nonneg,f.slopes]
  exact add_nonneg (hg s hs') (mul_nonneg (sq_nonneg _)
    (f.curvature ⟨hc.1.le,hc.2⟩ (f.unit X c r) hr hs))

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family

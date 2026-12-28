import Papers.ConvexTurn
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Direct
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

namespace Flat

lemma eliminate {φ A S : ℝ} (ha : 0<a) (hs : 0<S) (hc : S^2+e^2=1)
    (hu : 2*a*P*S=φ-e*sin φ) (hw : 2*a*A=S*sin φ)
    (ht : h=1+A-P*e) (hr : P+h*e=e+S*z) :
    φ=2*a*z ∧ h=1-e*z/S+sin (2*a*z)/(2*a*S) := by
  have he : φ=2*a*z := by
    apply mul_left_cancel₀ hs.ne'
    linear_combination 2*a*hr - 2*a*e*ht -e*hw +2*a*P*hc - S*hu
  refine ⟨he,?_⟩
  rw [← he]
  field_simp
  linear_combination 2*a*S*ht - e*hu + S*hw + sin φ*hc - e*he

lemma equations {H : Interior p ℓ} (A : Fit H e h z v) (hz : 0<z)
    (hm : (param H).m=0) (hc : cos (angle (param H) z v+arctan z)=e) :
    arctan z+(param H).a*z=arccos e/2 ∧
    ratio (param H) z v=e+√(1-e^2)*z ∧
    h=1-e*z/√(1-e^2)+sin (2*(param H).a*z)/(2*(param H).a*√(1-e^2)) := by
  have K := A.arc
  have hs := K.st
  have hl := K.half
  have ht := A.time.symm
  rw [stepAt,hc] at ht
  rw [angle_convex hm] at hc hl hs
  change 0<sin (θ z v) at hs
  change cos (θ z v)=e at hc
  have hu := lateral hm K
  have hr := (A.full.resolve_left hz.ne.symm).trans (size hm z v)
  have hg := sin_sq_add_cos_sq (θ z v)
  rw [hc] at hu hr hg
  have hp : √(1-e^2)=sin (θ z v) := by
    rw [show 1-e^2=sin (θ z v)^2 by linarith only [hg],sqrt_sq hs.le]
  have ha : arccos e=θ z v := by
    rw [← hc]
    apply arccos_cos
    · exact add_nonneg (arctan_nonneg.mpr K.pos.le) (arctan_nonneg.mpr hz.le)
    unfold θ
    linarith only [hl,arctan_lt_pi_div_two z]
  obtain ⟨hφ,hh⟩ := eliminate (param H).ha hs hg hu (forward hm z v) ht hr
  rw [hp,ha]
  refine ⟨?_,(size hm z v).trans (by rw [hc]),hh⟩
  unfold θ
  unfold φ at hφ
  linarith only [hφ]

theorem convex_best (H : Interior p 0) (he : 0≤e) (he' : e<1)
    (B : Best p 0 e h) : ∃ z>0, arctan z+(param H).a*z=arccos e/2 ∧
    amplitude p 0 h e=e+√(1-e^2)*z ∧
    h=1-e*z/√(1-e^2)+sin (2*(param H).a*z)/(2*(param H).a*√(1-e^2)) := by
  obtain ⟨z,hz,S⟩ := (best_iff_aligned H he he').mp B
  obtain ⟨ht,hc⟩ := from_aligned H he he' S
  subst h
  have hm : (param H).m=0 := by change -(0:ℝ)/(1-0)=0;norm_num
  obtain ⟨hu,hv,hw⟩ := equations (best_fit H he he' hz.1) hz.1 hm hc
  exact ⟨z,hz.1,hu,((site H he he' hz.1.le).data he he').2.trans hv,hw⟩

end Flat

end Relative.Direct
end PL01.Family

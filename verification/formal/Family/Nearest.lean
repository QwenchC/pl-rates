import Family.Forced
/-! A nearest global line minimizer must select the prescribed step at equality. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]


namespace Tight
variable {κ : Param} {F : Smooth E} {x y : E} {t h : ℝ}
variable (H : Tight κ F x y)
include H

lemma link_exact (ht : t ∈ Icc (0:ℝ) 1) :
    let v := t • link κ κ.d (F.g x) (F.g y)
    F.g (y+v)=F.g y+v ∧
    2*F.f (y+v)=2*F.f y+2*⟪F.g y,v⟫+‖v‖^2 := by
  intro v
  have h := (zig κ).stability (star_spec κ).1 H.pl H.lower H.nonneg x ht
  change ‖F.g (step F (1+κ.d) x+t • link κ κ.d (F.g x) (F.g (step F (1+κ.d) x)))-
    F.g (step F (1+κ.d) x)-t • link κ κ.d (F.g x) (F.g (step F (1+κ.d) x))‖^2 ≤
    _*(κ.Q*F.f x-F.f (step F (1+κ.d) x)) at h
  rw [← H.move,H.hit,sub_self,mul_zero] at h
  have he : F.g (y+v)-F.g y-v=0 := norm_eq_zero.mp (by nlinarith only [h])
  have hu : F.g (y+v)=F.g y+v := sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he)
  have ht := upper_quad F y (y+v)
  have hl := upper_quad F (y+v) y
  rw [show y+v-(y-F.g y) = F.g y+v by abel,norm_add_sq_real] at ht
  rw [hu,show y-(y+v-(F.g y+v))=F.g y by abel,norm_add_sq_real] at hl
  exact ⟨hu,by linarith only [ht,hl]⟩

lemma first_difference :
    2*(F.f x-F.f y)=‖(1+κ.d) • F.g x‖^2-κ.n*‖κ.d • F.g x+F.g y‖^2 := by
  have he := H.active.2
  rw [slack,excess,show x-(y-F.g y)=(1+κ.d) • F.g x+F.g y by rw [H.move,step];module,
    show F.g x-((1+κ.d) • F.g x+F.g y)= -(κ.d • F.g x+F.g y) by module,
    norm_neg,norm_add_sq_real,real_inner_smul_left,H.orthogonal,H.active.1] at he
  linarith only [he,H.hit]

lemma scaled_gap (ht : t ∈ Icc (0:ℝ) 1) :
    t^2*(F.f x-F.f y) ≤ F.f (y+t • (1+κ.d) • F.g x)-F.f y := by
  let V := link κ κ.d (F.g x) (F.g y)
  let W := (1+κ.d) • F.g x
  let Z := κ.d • F.g x+F.g y
  have hv : W-V=κ.n • Z := by unfold W V link Z k Param.n;module
  have h : ⟪F.g y,W⟫=0 := by rw [real_inner_comm];unfold W;rw [real_inner_smul_left,H.orthogonal,mul_zero]
  have hn : (1-κ.lower)*κ.n^2=κ.n := by
    have hm := κ.npos
    change (1-(-κ.m/κ.n))*κ.n^2=κ.n
    field_simp
    unfold Param.n
    ring
  obtain ⟨h1,h2⟩ := H.link_exact ht
  have h3 := H.lower (y+t • V) (y+t • W)
  change F.g (y+t • V)=F.g y+t • V at h1
  change 2*F.f (y+t • V)=2*F.f y+2*⟪F.g y,t • V⟫+‖t • V‖^2 at h2
  rw [h1,add_sub_add_left_eq_sub,← smul_sub] at h3
  have hn' : (1-κ.lower)*‖t • (W-V)‖^2=t^2*κ.n*‖Z‖^2 := by
    rw [hv,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
    linarith only [congrArg (fun a => t^2*a*‖Z‖^2) hn]
  have h4 := norm_add_sq_real (t • V) (t • (W-V))
  rw [← smul_add,add_sub_cancel,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h4
  rw [inner_add_left,real_inner_smul_right,inner_sub_right,h] at h3
  rw [real_inner_smul_right] at h2
  have h5 : 2*(F.f x-F.f y)=‖W‖^2-κ.n*‖Z‖^2 := H.first_difference
  change _ ≤ F.f (y+t • W)-F.f y
  linarith only [h2,h3,h4,hn',congrArg (fun a => t^2*a) h5]

theorem shorter (ht : |h| ≤ 1+κ.d) (hh : h ≠ 1+κ.d) :
    F.f y < F.f (step F h x) := by
  have hx : F.f y < F.f x := by rw [H.hit];exact mul_lt_of_lt_one_left H.pos κ.Qlt
  rcases le_or_gt 0 h with hp|hp
  · let s := 1+κ.d
    have hs : 0 < s := add_pos zero_lt_one κ.dpos
    have h0 : h < s := lt_of_le_of_ne ((le_abs_self h).trans ht) hh
    let t := (s-h)/s
    have ht' : 0 < t := div_pos (sub_pos.mpr h0) hs
    have ht'' : t ≤ 1 := (div_le_iff₀ hs).mpr (by linarith only [hp])
    have he : y+t • (1+κ.d) • F.g x=step F h x := by
      rw [H.move,step,step,smul_smul,show t*(1+κ.d)=1+κ.d-h from div_mul_cancel₀ _ hs.ne']
      module
    rw [← he]
    exact sub_pos.mp ((mul_pos (pow_pos ht' 2) (sub_pos.mpr hx)).trans_le
      (H.scaled_gap ⟨ht'.le,ht''⟩))
  have hl := (abs_le.mp (F.quadratic x ((-h) • F.g x))).1
  rw [show x+(-h) • F.g x=step F h x by unfold step;module,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hl
  have hb : 0 < 2+h := by linarith only [(abs_le.mp ht).1,κ.dlt]
  have h1 := mul_pos (mul_pos (neg_pos.mpr hp) hb) (pow_pos H.pos_grad 2)
  linarith only [h1,hx,hl]

theorem nearest (ht : |h| ≤ 1+κ.d) (hu : F.f (step F h x) ≤ F.f y) :
    h=1+κ.d := by
  by_contra hn
  exact (H.shorter ht hn).not_ge hu

end Tight
#print axioms Tight.scaled_gap
#print axioms Tight.nearest
end PL01.Family

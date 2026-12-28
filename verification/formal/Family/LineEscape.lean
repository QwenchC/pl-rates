import Family.CapMix
/-! A second-order two-point obstruction to attainment at a nearest minimum. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]


variable {κ : Param} {F : Smooth E} {x y z : E} {w s b a : ℝ}

namespace Choice

variable (κ : Param) (D : Axes E) (w b a : ℝ)

def alt := κ.seqC*b-(κ.seqC-starZ κ)

def mixV (s : ℝ) :=
  (1-(1-b)/a*s) • (s⁻¹ • past κ D w s)+(1-b) • (D.u-κ.seqC • D.e)

def mixL (s : ℝ) :=
  (1-(1-b)/a*s)*(2*(k κ κ.d*(M (starZ κ)*w))*⟪unitLink κ D,past κ D w s⟫/s^2)

omit [CompleteSpace E] in
lemma limiting (hw : 0 < w) :
    Tendsto (fun s => mixL κ D w b a s+‖alt κ b • D.e-mixV κ D w b a s‖^2-
      κ.m*‖mixV κ D w b a s‖^2) (𝓝[>] 0) (𝓝 (κ.seqB+κ.n*b^2-κ.m*(alt κ b)^2)) := by
  have h1 : Tendsto (fun s => 1-(1-b)/a*s) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using (show ContinuousWithinAt (fun s => 1-(1-b)/a*s) (Ioi 0) 0 by fun_prop).tendsto
  have h2 : Tendsto (mixV κ D w b a) (𝓝[>] 0) (𝓝 (alt κ b • D.e+(-b) • D.u)) := by
    have hv := (h1.smul (first κ D hw)).add (tendsto_const_nhds
      (x:=(1-b) • (D.u-κ.seqC • D.e)))
    rw [one_smul,show starZ κ • D.e-D.u+(1-b) • (D.u-κ.seqC • D.e)=
        alt κ b • D.e+(-b) • D.u by unfold alt;module] at hv
    exact hv
  have h3 := (h1.mul (second κ D hw)).add
    (((tendsto_const_nhds (x:=alt κ b • D.e)).sub h2).norm.pow 2)
  have h4 := h3.sub ((tendsto_const_nhds (x:=κ.m)).mul (h2.norm.pow 2))
  rw [one_mul,show alt κ b • D.e-(alt κ b • D.e+(-b) • D.u)=b • D.u by module,
    axes_sq D.en D.un D.eu,norm_smul,Real.norm_eq_abs,D.un,mul_one,sq_abs,neg_sq] at h4
  rw [Param.n,show κ.seqB+(1-κ.m)*b^2-κ.m*(alt κ b)^2=
    κ.seqB+b^2-κ.m*((alt κ b)^2+b^2) by ring]
  exact h4

omit [CompleteSpace E] in
lemma mixEq (ha : 0 < a) (hs : 0 < s) :
    (1-(1-b)/a*s) • past κ D w s+((1-b)/a*s) • a • (D.u-κ.seqC • D.e)=
      s • mixV κ D w b a s := by
  unfold mixV
  match_scalars <;> field_simp

omit [CompleteSpace E] in
lemma mixHeight (hs : 0 < s) :
    (1-(1-b)/a*s)*(2*(k κ κ.d*(M (starZ κ)*w))*⟪unitLink κ D,past κ D w s⟫)
      +((1-b)/a*s)*0=s^2*mixL κ D w b a s := by
  rw [mul_zero,add_zero]
  unfold mixL
  field_simp
end Choice

namespace Tight
open Choice
variable (H : Tight κ F x y) (J : Tight κ F y z)
include H J

lemma eventually_lower (hb : b < 0)
    (hs : κ.seqB+κ.n*b^2-κ.m*(alt κ b)^2 < 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), F.f (y+s • alt κ b • H.frame.e) < F.f y := by
  let a := κ.d*‖F.g y‖
  have ha : 0 < a := mul_pos κ.dpos (by rw [H.speed];exact mul_pos (rho_pos _ _) H.pos_grad)
  obtain ⟨w,hw,he⟩ := H.exists_scale
  have h1 := (limiting κ H.frame w b a hw).eventually (gt_mem_nhds hs)
  have h2 : ∀ᶠ s in 𝓝[>] (0:ℝ), (1-b)/a*s ∈ Icc (0:ℝ) 1 := by
    have h0 : Tendsto (fun s => (1-b)/a*s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (show ContinuousWithinAt (fun s => (1-b)/a*s) (Ioi 0) 0 by fun_prop).tendsto
    filter_upwards [self_mem_nhdsWithin,h0.eventually (gt_mem_nhds zero_lt_one)] with s (h : 0 < s) hs'
    exact ⟨mul_nonneg (div_nonneg (by linarith only [hb]) ha.le) h.le, le_of_lt hs'⟩
  filter_upwards [h1,h2,back_eventually κ hw,self_mem_nhdsWithin] with s hu ht hh (h : 0 < s)
  have h3 := Choice.Cap.combine H.lower (H.pastCap hw he hh) (H.future J) ht
  rw [mixEq κ H.frame w b a ha h,mixHeight κ H.frame w b a h] at h3
  have h4 := h3.project (C:=s • alt κ b • H.frame.e)
    (by
      change ⟪F.g y,s • alt κ b • ‖F.g x‖⁻¹ • F.g x⟫=0
      rw [real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm,
        H.orthogonal];ring)
  rw [← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs] at h4
  change mixL κ H.frame w b a s+‖alt κ b • H.frame.e-mixV κ H.frame w b a s‖^2-
      κ.m*‖mixV κ H.frame w b a s‖^2 < 0 at hu
  linarith only [h4,mul_neg_of_pos_of_neg (pow_pos h 2) hu]

theorem escape (h : 1 < κ.Xi) :
    ∃ t, 1+κ.d < t ∧ F.f (step F t x) < F.f y := by
  let b := obstruction κ.n κ.seqC (starZ κ) κ.seqB
  have hu := (star_interval κ).2.trans κ.cgt
  have hb : b < 0 := obstruction_neg κ.npos (zero_lt_one.trans κ.cgt) hu κ.seqBpos
  obtain ⟨s,hs,ht⟩ := (eventually_mem_nhdsWithin.and (H.eventually_lower J hb
    (witness κ.npos hu κ.seqBpos h))).exists
  have hs' : 0 < s := hs
  have hc : 0 < κ.seqC := zero_lt_one.trans κ.cgt
  have ha : alt κ b < 0 :=
    sub_neg.mpr ((mul_neg_of_pos_of_neg hc hb).trans (sub_pos.mpr hu))
  have hn := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs' ha) (inv_pos.mpr H.pos_grad)
  refine ⟨1+κ.d-s*alt κ b*‖F.g x‖⁻¹,by linarith only [hn],?_⟩
  have he : y+s • alt κ b • H.frame.e=step F (1+κ.d-s*alt κ b*‖F.g x‖⁻¹) x := by
    change y+s • alt κ b • ‖F.g x‖⁻¹ • F.g x=_
    rw [H.move,step,step]
    module
  rwa [← he]

end Tight
#print axioms Tight.escape
end PL01.Family

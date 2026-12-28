import PL01.Average
/-! Preservation of the global PL inequality under sufficiently small
mollification, with an arbitrarily small loss in the PL parameter. -/
open Set Real Filter Metric MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {o x y : E} {p q R : ℝ}

def Smooth.subtract (F : Smooth E) (c : ℝ) : Smooth E where
  f u := F.f u-c
  g := F.g
  lip := F.lip
  grad u := hasGradientAt_iff_hasFDerivAt.mpr ((F.grad u).hasFDerivAt.sub_const c)

lemma strong_pair (hp : 0 < p) (hs :
    F.f x+⟪F.g x,y-x⟫+p/2*‖y-x‖^2 ≤ F.f y) :
    2*p*(F.f x-F.f y) ≤ ‖F.g x‖^2 := by
  have hn := sq_nonneg ‖F.g x+p • (y-x)‖
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hn
  linarith only [hn,mul_le_mul_of_nonneg_left hs hp.le]

namespace Basin
variable (B : Basin F p o)
include B
lemma nonneg (x : E) : 0 ≤ F.f x :=
  le_trans (by have := B.pos;positivity) (B.low x)
lemma upper (x : E) : F.f x ≤ ‖x-o‖^2/2 := by
  have h := upper_quad F o x
  rw [grad_zero F B.nonneg B.zero,B.zero,sub_zero,norm_zero] at h
  linarith
lemma g_lower (x : E) : p*‖x-o‖ ≤ ‖F.g x‖ := by
  have hp := B.pos
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  linarith only [mul_le_mul_of_nonneg_left (B.low x) hp.le,B.pl x]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (φ : ContDiffBump (0:E))

lemma moll_nn (x : E) : 0 ≤ (F.mollify φ).f x :=
  (Avg.const φ (0:ℝ)).ge.trans
    (Avg.mono φ continuous_const (F.avf_cont x) (fun _ _ => B.nonneg _))

lemma moll_small : (F.mollify φ).f o ≤ φ.rOut^2/2 := by
  refine (Avg.mono φ (F.avf_cont o) continuous_const ?_).trans (Avg.const φ _).le
  intro t ht
  refine (B.upper _).trans ?_
  rw [show o-t-o = -t by abel,norm_neg]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht.le 2) (by norm_num)

lemma moll_lower (hx : R ≤ ‖x-o‖) (he : φ.rOut ≤ R) :
    p/2*(R-φ.rOut)^2 ≤ (F.mollify φ).f x := by
  refine (Avg.const φ _).ge.trans (Avg.mono φ continuous_const (F.avf_cont x) ?_)
  intro t ht
  refine le_trans ?_ (B.low (x-t))
  have hl : R-φ.rOut ≤ ‖x-t-o‖ := by
    have h := norm_sub_norm_le (x-o) t
    rw [show x-o-t=x-t-o by abel] at h
    linarith only [h,hx,ht]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr he) hl 2)
    (half_pos B.pos).le

lemma moll_away (hq : 0 < q) (hp : q < p)
    (hx : R ≤ ‖x-o‖) (he : √q*(p*R+φ.rOut) ≤ √p*(p*R-φ.rOut)) :
    2*q*(F.mollify φ).f x ≤ ‖(F.mollify φ).g x‖^2 := by
  let G := F.mollify φ
  have hp' := B.pos
  have hg : ‖G.g x-F.g x‖ ≤ φ.rOut := F.avg_close φ x
  have ha : p*R-φ.rOut ≤ ‖G.g x‖ := by
    have h := norm_sub_norm_le (F.g x) (G.g x)
    rw [norm_sub_rev] at h
    linarith only [h,hg,B.g_lower x,mul_le_mul_of_nonneg_left hx hp'.le]
  have hb : √q*(‖G.g x‖+2*φ.rOut) ≤ √p*‖G.g x‖ := by
    linarith only [he,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (sqrt_le_sqrt hp.le))]
  have hh : 2*p*G.f x ≤ (‖G.g x‖+2*φ.rOut)^2 := by
    change 2*p*Avg.avg φ (fun t => F.f (x-t)) ≤ _
    rw [← Avg.cmul]
    refine (Avg.mono φ (continuous_const.mul (F.avf_cont x)) continuous_const ?_).trans
      (Avg.const φ _).le
    intro t ht
    refine (B.pl (x-t)).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    have h1 := norm_sub_le (F.g (x-t)-F.g x) (G.g x-F.g x)
    rw [sub_sub_sub_cancel_right] at h1
    have h2 := F.lip (x-t) x
    rw [show x-t-x= -t by abel,norm_neg] at h2
    linarith only [h1,h2,hg,ht,norm_sub_norm_le (F.g (x-t)) (G.g x)]
  have ht := φ.rOut_pos
  have hc := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow,mul_pow (√p),sq_sqrt hq.le,sq_sqrt hp'.le] at hc
  apply le_of_mul_le_mul_left _ hp'
  change p*(2*q*G.f x) ≤ p*‖G.g x‖^2
  linarith only [hc,mul_le_mul_of_nonneg_left hh hq.le]

lemma preservation (hq : 0 < q) (hp : q < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : ContDiffBump (0:E), φ.rOut < δ →
      ∃ c : ℝ, c ∈ Icc (0:ℝ) (φ.rOut^2/2) ∧
        (∀ y, c ≤ (F.mollify φ).f y) ∧ (∃ u, (F.mollify φ).f u=c) ∧
        PL ((F.mollify φ).subtract c) q := by
  obtain ⟨L,hL,hstrong⟩ := B.inner
  let R := L/2
  have hr : 0 < R := half_pos hL
  have hp' := B.pos
  have H : ∀ᶠ ε : ℝ in 𝓝 (0:ℝ), ε < R ∧
      ε^2/2 < p/2*(R-ε)^2 ∧ √q*(p*R+ε) < √p*(p*R-ε) := by
    refine (gt_mem_nhds hr).and (Eventually.and ?_ ?_)
    · apply (show Continuous (fun ε : ℝ => ε^2/2) by fun_prop).continuousAt.tendsto.eventually_lt
        (show Continuous (fun ε : ℝ => p/2*(R-ε)^2) by fun_prop).continuousAt.tendsto
      simp only [sub_zero,zero_pow (by decide : 2 ≠ 0),zero_div]
      positivity
    · apply (show Continuous (fun ε => √q*(p*R+ε)) by fun_prop).continuousAt.tendsto.eventually_lt
        (show Continuous (fun ε => √p*(p*R-ε)) by fun_prop).continuousAt.tendsto
      simpa using mul_lt_mul_of_pos_right (sqrt_lt_sqrt hq.le hp) (mul_pos hp' hr)
  obtain ⟨δ,hδ,small⟩ := Metric.eventually_nhds_iff.mp H
  refine ⟨δ,hδ,?_⟩
  intro φ hφ
  obtain ⟨h1,h2,h3⟩ := small (show dist φ.rOut (0:ℝ) < δ by
    rwa [dist_zero_right,Real.norm_eq_abs,abs_of_pos φ.rOut_pos])
  let G := F.mollify φ
  obtain ⟨u,hu,hm⟩ := (isCompact_closedBall o R).exists_isMinOn
    (nonempty_closedBall.mpr hr.le) G.cont_f.continuousOn
  have h0 : G.f u ≤ G.f o := isMinOn_iff.mp hm o (mem_closedBall_self hr.le)
  have hmin : ∀ y, G.f u ≤ G.f y := by
    intro y
    rcases le_total (dist y o) R with hy|hy
    · exact isMinOn_iff.mp hm _ (mem_closedBall.mpr hy)
    rw [dist_eq_norm] at hy
    exact h0.trans ((B.moll_small φ).trans (h2.le.trans (B.moll_lower φ hy h1.le)))
  refine ⟨G.f u,⟨B.moll_nn φ _,h0.trans (B.moll_small φ)⟩,hmin,⟨u,rfl⟩,?_⟩
  intro x
  change 2*q*(G.f x-G.f u) ≤ ‖G.g x‖^2
  rcases le_total R ‖x-o‖ with hx|hx
  · have hab : 2*q*G.f x ≤ ‖G.g x‖^2 := B.moll_away φ hq hp hx h3.le
    have hn : 0 ≤ G.f u := B.moll_nn φ _
    linarith only [hab,mul_nonneg hq.le hn]
  have hloc (z : E) (hz : ‖z-o‖ ≤ R) (t : E) (ht : ‖t‖ < φ.rOut) :
      z-t ∈ ball o L := by
    rw [mem_ball,dist_eq_norm,show z-t-o=z-o-t by abel]
    refine lt_of_le_of_lt (norm_sub_le _ _) ?_
    unfold R at *
    linarith only [hz,ht,h1]
  rw [mem_closedBall,dist_eq_norm] at hu
  have hs : G.f x+⟪G.g x,u-x⟫+p/2*‖u-x‖^2 ≤ G.f u := by
    apply F.avg_tangent φ
    intro t ht
    simpa only [sub_sub_sub_cancel_right] using
      hstrong (x-t) (hloc x hx t ht) (u-t) (hloc u hu t ht)
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith : 2*q ≤ 2*p)
    (sub_nonneg.mpr (hmin x))) (strong_pair hp' hs)

#print axioms preservation
end Basin
end PL01

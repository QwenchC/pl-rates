import Family.PairChecks
/-! Practical two-step schemes. The three displayed coefficients are exact terminating decimals. -/
open Real Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {x y z o : E} {s d d' Q Q' j j' Γ P t T : ℝ}


/-- Evaluate g at x and x−a g(x). Reuse the first value for the correction. -/
def two (a b c : ℝ) (g : E → E) (x : E) :=
  gd b g (gd a g x)-c • g x

lemma nonincrease (F : Smooth E) (x : E) (hh : s ∈ Icc (0:ℝ) 1) :
    F.f (step F (1+s) x) ≤ F.f x := by
  have hv := (le_abs_self _).trans (F.quadratic x (-(1+s) • F.g x))
  rw [neg_smul,← sub_eq_add_neg,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [hh.1] : 0 ≤ 1+s)] at hv
  have h : 0 ≤ 1-s^2 := by nlinarith only [hh.1,hh.2]
  unfold step
  linarith only [hv,mul_nonneg h (sq_nonneg ‖F.g x‖)]

lemma roundoff {z y : E} {ε b : ℝ} (he : 0 ≤ ε) (hb : |b| ≤ ε) (hn : ∀ u, 0 ≤ F.f u) :
    F.f (z+b • F.g y) ≤ (1+ε)*F.f z+(ε+ε^2)*F.f y := by
  have h := (le_abs_self _).trans (F.quadratic z (b • F.g y))
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow] at h
  have hg : |⟪F.g z,F.g y⟫| ≤ F.f z+F.f y := by
    have hh := abs_real_inner_le_norm (F.g z) (F.g y)
    linarith only [hh,sq_nonneg (‖F.g z‖-‖F.g y‖),F.descent hn z,F.descent hn y]
  have he' := (le_abs_self (b*⟪F.g z,F.g y⟫)).trans
    (by rw [abs_mul]; exact mul_le_mul hb hg (abs_nonneg _) he : _ ≤ ε*(F.f z+F.f y))
  have he'' := mul_le_mul ((sq_le_sq₀ (abs_nonneg _) he).mpr hb) (F.descent hn y)
    (sq_nonneg _) (sq_nonneg _)
  linarith only [h,he',he'']

lemma rounded_coeff {b c ε a R : ℝ}
    (H : Coeff κ s κ.d κ.d κ.Q κ.Q κ.j κ.j Γ t T)
    (pl : PL F κ.p) (hl : Strong F κ.lower) (hn : ∀ y, 0 ≤ F.f y)
    (hs : s ∈ Icc (0:ℝ) 1) (hc : c=t*k κ s)
    (he : 0 ≤ ε) (hb : |1+κ.d-κ.n*t-b| ≤ ε)
    (ha : pairFactor κ.Q κ.Q t T ≤ a) (hr : (1+ε)*a+(ε+ε^2) ≤ R)
    (x : E) : F.f (two (1+s) b c F.g x) ≤ R*F.f x := by
  let y := step F (1+s) x
  let z := farther κ s κ.d t F x
  have hh : F.f z ≤ a*F.f x := (H.opt pl hl hn x).trans (mul_le_mul_of_nonneg_right ha (hn x))
  have hv := nonincrease F x hs
  have hq := roundoff (z:=z) (y:=y) he hb hn
  have h1 : two (1+s) b c F.g x = z+(1+κ.d-κ.n*t-b) • F.g y := by
    change y-b • F.g y-c • F.g x =
      y-(1+κ.d) • F.g y-t • link κ s (F.g x) (F.g y)+_
    rw [hc,link]
    module
  rw [h1]
  change F.f y ≤ F.f x at hv
  linarith only [hq,mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+ε by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ ε+ε^2 by positivity),mul_le_mul_of_nonneg_right hr (hn x)]

variable {L f₀ : ℝ} {f : E → ℝ} {g : E → E}

lemma two_scale (B : Objective f g L (L/2) f₀) (hL : 0 < L) (a b c : ℝ) (x : E) :
    two a b c (B.normalize hL).g x=two (a/L) (b/L) (c/L) g x := by
  have he (s : ℝ) : gd s (B.normalize hL).g = gd (s/L) g := by
    ext u
    change u-s • L⁻¹ • g u = u-(s/L) • g u
    rw [smul_smul,div_eq_mul_inv]
  rw [two,two,he,he]
  change _-c • L⁻¹ • g x=_
  rw [smul_smul,div_eq_mul_inv c L]

lemma normalize_half (B : Objective f g L (L/2) f₀) (hL : 0 < L) : PL (B.normalize hL) (1/2) := by
  have h := B.normalized_pl hL
  rwa [show L/2/L=(1:ℝ)/2 by field_simp] at h

namespace Check

theorem G_normalized (pl : PL F (1/2)) (hn : ∀ u, 0 ≤ F.f u) (x : E) :
    F.f (two 1.325853 1.323048282078 0.00125596062 F.g x) ≤ 0.03328778*F.f x := by
  have h1 : PL F G.p := by rwa [G_p]
  have h2 : Strong F G.lower := by rw [G_lower];exact lower_all F
  have hh : |1+G.d-G.n*0.00108-1.323048282078| ≤ 0.000000000001 := by
    rw [abs_le,G_n]
    constructor <;> linarith only [G_digits.1.1,G_digits.1.2]
  rw [show (1.325853:ℝ)=1+0.325853 by norm_num]
  apply rounded_coeff G_coeff h1 h2 hn (by constructor <;> norm_num)
    (by norm_num [PL01.Family.k,G_m]) (by norm_num) hh G_rate.1.le (by norm_num)

theorem general_pair (B : Objective f g L (L/2) f₀) (hL : 0 < L) (x : E) :
    f (two (1.325853/L) (1.323048282078/L) (0.00125596062/L) g x)-f₀ ≤ 0.03328778*(f x-f₀) := by
  have h := G_normalized (normalize_half B hL) (B.normalized_nn hL) x
  rw [two_scale] at h
  change L⁻¹*(f (two (1.325853/L) (1.323048282078/L) (0.00125596062/L) g x)-f₀) ≤ 0.03328778*(L⁻¹*(f x-f₀)) at h
  rw [mul_left_comm 0.03328778] at h
  exact le_of_mul_le_mul_left h (inv_pos.mpr hL)

theorem general_gain :
    0.03330375 < optimum (1/2) (-1)^2 ∧
    0.03328778 < 0.999521*optimum (1/2) (-1)^2 := by
  rw [optimum_interior goodG,G_eq]
  exact G_rate.2

theorem C_normalized (pl : PL F (1/2)) (hl : Strong F 0) (hn : ∀ u, 0 ≤ F.f u) (x : E) :
    F.f (two 1.369387 1.356304148626 0.0042 F.g x) ≤ 0.02614877*F.f x := by
  have h1 : PL F C.p := by rwa [C_p]
  have h2 : Strong F C.lower := by rw [C_lower];exact hl
  have hh : |1+C.d-C.n*0.0042-1.356304148626| ≤ 0.000000000001 := by
    rw [abs_le,C_n]
    constructor <;> linarith only [C_digits.1.1,C_digits.1.2]
  rw [show (1.369387:ℝ)=1+0.369387 by norm_num]
  apply rounded_coeff C_coeff h1 h2 hn (by constructor <;> norm_num)
    (by norm_num [PL01.Family.k,C_m]) (by norm_num) hh C_rate.1.le (by norm_num)

theorem convex_pair (B : Objective f g L (L/2) f₀) (hL : 0 < L) (hl : Lower f g 0) (x : E) :
    f (two (1.369387/L) (1.356304148626/L) (0.0042/L) g x)-f₀ ≤ 0.02614877*(f x-f₀) := by
  have hl' := normalize_lower B hL hl
  rw [zero_div] at hl'
  have h := C_normalized (normalize_half B hL) hl' (B.normalized_nn hL) x
  rw [two_scale] at h
  change L⁻¹*(f (two (1.369387/L) (1.356304148626/L) (0.0042/L) g x)-f₀) ≤ 0.02614877*(L⁻¹*(f x-f₀)) at h
  rw [mul_left_comm 0.02614877] at h
  exact le_of_mul_le_mul_left h (inv_pos.mpr hL)

theorem convex_gain :
    0.02627947 < optimum (1/2) (0)^2 ∧
    0.02614877 < 0.99503*optimum (1/2) (0)^2 := by
  rw [optimum_interior goodC,C_eq goodC]
  exact C_rate.2

#print axioms general_pair
#print axioms general_gain
#print axioms convex_pair
#print axioms convex_gain
end Check
end PL01.Family

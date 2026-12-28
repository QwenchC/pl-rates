import Papers.CoreDistance
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}

/-! Normalized trigonometric functions at the singular endpoint δ=0. -/
def tail (x : ℝ) := -dslope sinc 0 x

lemma sinc_regular (x : ℝ) : AnalyticAt ℝ sinc x := by
  by_cases h : x=0
  · subst x
    rw [sinc_eq_dslope]
    obtain ⟨p,hp⟩ := (analyticAt_sin (x:=0))
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  refine (analyticAt_sin.div analyticAt_id h).congr ?_
  filter_upwards [eventually_ne_nhds h] with y hy
  exact (sinc_of_ne_zero hy).symm

lemma sinc_flat : deriv sinc 0=0 := by
  have h := (sinc_regular 0).differentiableAt.hasDerivAt
  have e : HasDerivAt (fun y : ℝ => sinc (-y)) (deriv sinc 0*(-1)) 0 := by
    have h' := ((sinc_regular (-0)).differentiableAt.hasDerivAt).comp (0:ℝ)
      (hasDerivAt_id' (0:ℝ)).neg
    simp only [neg_zero] at h'
    exact h'
  simp only [sinc_neg] at e
  linarith only [h.unique e]

@[simp] lemma tail_zero : tail 0=0 := by simp only [tail,dslope_same,sinc_flat,neg_zero]

lemma tail_mul (x : ℝ) : x*tail x=1-sinc x := by
  have h := sub_smul_dslope sinc 0 x
  rw [sub_zero,smul_eq_mul,sinc_zero] at h
  rw [tail,mul_neg,h,neg_sub]

lemma tail_regular (x : ℝ) : AnalyticAt ℝ tail x := by
  by_cases h : x=0
  · subst x
    obtain ⟨p,hp⟩ := sinc_regular 0
    exact AnalyticAt.neg ⟨_,hp.has_fpower_series_dslope_fslope⟩
  have hd : AnalyticAt ℝ (fun y => (1-sinc y)/y) x :=
    (analyticAt_const.sub (sinc_regular x)).div analyticAt_id h
  refine hd.congr ?_
  filter_upwards [eventually_ne_nhds h] with y hy
  rw [div_eq_iff hy,mul_comm,tail_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}

@[fun_prop] lemma sinc_cda {F : E → ℝ} {r : ℕ∞ω} (h : ContDiffAt ℝ r F x₀) :
    ContDiffAt ℝ r (fun x => sinc (F x)) x₀ :=
  (sinc_regular _).contDiffAt.comp x₀ h

@[fun_prop] lemma tail_cda {F : E → ℝ} {r : ℕ∞ω} (h : ContDiffAt ℝ r F x₀) :
    ContDiffAt ℝ r (fun x => tail (F x)) x₀ :=
  (tail_regular _).contDiffAt.comp x₀ h

end PL01.Family.Coin.Fixed.Core.Saddle

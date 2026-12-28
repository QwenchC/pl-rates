import PL01.Strong
/-! Exact one-dimensional result. The strictly worse behavior requires at least two
real dimensions, even if only one step is considered. -/
open Real Set
open scoped RealInnerProductSpace
noncomputable section
namespace PL01

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma Smooth.cont (F : Smooth E) : Continuous F.g := by
  have h : LipschitzWith 1 F.g := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    simpa using F.lip x y
  exact h.continuous

lemma Smooth.descent (F : Smooth E) (hn : ∀ u, 0 ≤ F.f u) (x : E) :
    ‖F.g x‖^2 ≤ 2*F.f x := by
  have h := upper_quad F x (x-F.g x)
  rw [sub_self,norm_zero] at h
  linarith only [h,hn (x-F.g x)]

lemma smooth_cross {F : Smooth E} {x : E} {t h p : ℝ} (hn : ∀ u, 0 ≤ F.f u)
    (ht : t ∈ Icc (0:ℝ) h) (hg : F.g (step F t x) = 0) (hv : F.f (step F t x) = 0) :
    F.f (step F h x) ≤ scRate p h * F.f x := by
  by_cases h0 : F.g x = 0
  · simp [step,h0] at hv ⊢
    simp [hv]
  have hl := F.lip x (step F t x)
  rw [hg,step,sub_zero,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at hl
  have ht1 : 1 ≤ t := le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.mpr h0)
  have hu := upper_quad F (step F t x) (step F h x)
  rw [hg,hv,norm_zero,sub_zero,step,step,
    show x-h • F.g x-(x-t • F.g x) = -((h-t) • F.g x) by module,
    norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),mul_pow] at hu
  have hc : (h-t)^2*‖F.g x‖^2 ≤ scRate p h*(2*F.f x) := by
    unfold scRate
    have hh : 0 ≤ h-t := sub_nonneg.mpr ht.2
    have hh' : h-t ≤ max (1-p*h) (h-1) :=
      le_trans (by linarith only [ht1]) (le_max_right _ _)
    have hh'' := F.descent hn x
    exact mul_le_mul (pow_le_pow_left₀ hh hh' 2) hh'' (by positivity) (by positivity)
  unfold step
  linarith only [hu,hc]

variable {F : Smooth ℝ} {p h x : ℝ}

lemma line_product (hp : 0 < p) (pl : PL F p) (hn : ∀ u, 0 ≤ F.f u) (hh : 0 < h)
    (nozero : ∀ t ∈ Icc (0:ℝ) h, F.g (step F t x) ≠ 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) h) :
    2*p*√(F.f x)*√(F.f (step F t x)) ≤ F.g (step F t x)*F.g x := by
  have hc : Continuous (fun r => F.g (step F r x)*F.g x) := by
    exact (F.cont.comp (show Continuous (fun r => step F r x) by unfold step;fun_prop)).mul
      continuous_const
  have H : 0 ≤ F.g (step F t x)*F.g x := by
    by_contra! H
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' ht.1 hc.continuousOn
      (show 0 ∈ Icc (F.g (step F t x)*F.g x) (F.g (step F 0 x)*F.g x) from
        ⟨H.le,by simpa [step] using mul_self_nonneg (F.g x)⟩)
    rcases mul_eq_zero.mp hs' with hg|hg
    · exact nozero s ⟨hs.1,hs.2.trans ht.2⟩ hg
    · exact nozero 0 (left_mem_Icc.mpr hh.le) (by simp [step,hg])
  apply (sq_le_sq₀ (by positivity) H).mp
  have ht' := mul_le_mul (pl (step F t x)) (pl x) (mul_nonneg (by positivity) (hn _)) (by positivity)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at ht'
  rw [mul_pow,mul_pow,sq_sqrt (hn x),sq_sqrt (hn _),mul_pow]
  linarith only [ht']

lemma line_step (hp : 0 < p) (pl : PL F p) (hn : ∀ u, 0 ≤ F.f u) (hh : 0 < h) (x : ℝ) :
    F.f (step F h x) ≤ scRate p h * F.f x := by
  by_cases hc : ∃ t ∈ Icc (0:ℝ) h, F.g (step F t x) = 0
  · obtain ⟨t,ht,hg⟩ := hc
    apply smooth_cross hn ht hg
    have hl := pl (step F t x)
    rw [hg,norm_zero] at hl
    exact le_antisymm (le_of_mul_le_mul_left (by simpa using hl) (by positivity : 0 < 2*p)) (hn _)
  push Not at hc
  let q t := √(F.f (step F t x))
  let q' t := (F.g (step F t x) * (-F.g x))/(2*q t)
  have hpos {t : ℝ} (ht : t ∈ Icc (0:ℝ) h) : 0 < F.f (step F t x) :=
    lt_of_le_of_ne (hn _) (fun he => hc t ht (grad_zero F hn he.symm))
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) h) : HasDerivWithinAt q (q' t) (Icc 0 h) t := by
    have hD : HasDerivAt (fun u => step F u x) (-F.g x) t := by
      simpa [step] using ((hasDerivAt_id' t).smul_const (F.g x)).const_sub x
    have hE := apply_chain_at (F.grad _) hD
    rw [Real.inner_apply] at hE
    exact (hE.sqrt (hpos ht).ne').hasDerivWithinAt
  have hb (t : ℝ) (_ : t ∈ Icc (0:ℝ) h) :
      HasDerivWithinAt (fun u => √(F.f x)-u*(p*√(F.f x))) (-(p*√(F.f x))) (Icc 0 h) t := by
    simpa using (((hasDerivAt_id' t).mul_const (p*√(F.f x))).const_sub (√(F.f x))).hasDerivWithinAt
      (s:=Icc 0 h)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) h) : q' t ≤ -(p*√(F.f x)) := by
    have po : 0 < q t := sqrt_pos.mpr (hpos ht)
    rw [show q' t = (F.g (step F t x) * (-F.g x))/(2*q t) from rfl,div_le_iff₀ (by positivity)]
    unfold q
    linarith only [line_product hp pl hn hh hc ht]
  have H := compare_Icc (by simp [q,step]) hd hb he h (right_mem_Icc.mpr hh.le)
  have H' : q h ≤ max (1-p*h) (h-1)*√(F.f x) := by
    apply H.trans
    linarith only [mul_le_mul_of_nonneg_right (le_max_left (1-p*h) (h-1)) (sqrt_nonneg (F.f x))]
  have hs := pow_le_pow_left₀ (show 0 ≤ q h from sqrt_nonneg _) H' 2
  unfold q at hs
  rwa [sq_sqrt (hn _),mul_pow,sq_sqrt (hn _)] at hs

theorem line_rate (hp : 0 < p) (hp' : p < 1) (hh : 0 < h) :
    (∀ F : Smooth ℝ, PL F p → (∀ u, 0 ≤ F.f u) → ∀ x : ℝ, ∀ n : ℕ,
      F.f ((step F h)^[n] x) ≤ scRate p h ^ n * F.f x) ∧
    (∃ (F : Smooth ℝ) (x : ℝ), PL F p ∧ (∀ u, 0 ≤ F.f u) ∧ (∃ u, F.f u = 0) ∧
      0 < F.f x ∧ ∀ n : ℕ, F.f ((step F h)^[n] x) = scRate p h ^ n * F.f x) := by
  constructor
  · intro F pl hn
    exact iterate_bound (sq_nonneg _) (line_step hp pl hn hh)
  have ex : ∃ s : ℝ, p ≤ s ∧ s ≤ 1 ∧ scRate p h = (1-h*s)^2 := by
    unfold scRate
    rcases le_total (h-1) (1-p*h) with he|he
    · exact ⟨p,le_rfl,hp'.le,by rw [max_eq_left he,mul_comm p h]⟩
    · exact ⟨1,hp'.le,le_rfl,by rw [max_eq_right he];ring⟩
  obtain ⟨s,hps,hs',he⟩ := ex
  have hs := hp.trans_le hps
  let Q := quad ℝ hs.le hs'
  refine ⟨Q,1,quad_pl _ _ hps,?_,⟨0,?_⟩,?_,?_⟩
  · intro u
    change 0 ≤ s/2*‖u‖^2
    positivity
  · change s/2*‖(0:ℝ)‖^2 = 0
    simp
  · change 0 < s/2*‖(1:ℝ)‖^2
    simpa using hs
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have ht (y : ℝ) : Q.f (step Q h y) = scRate p h * Q.f y := by
        rw [he]
        exact quad_step hs.le hs' y h
      rw [Function.iterate_succ_apply',ht,ih,pow_succ',mul_assoc]

#print axioms line_rate
end PL01

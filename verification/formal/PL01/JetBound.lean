import PL01.Jet
/-! A quantitative estimate at one step, allowing a modulus of continuity
of the gradient's linearization at just the limiting point. -/
open Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace PL01

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {o x : E} {H : E →L[ℝ] E} {p h ε δ : ℝ}

lemma scRate_le (hp : 0 < p) (hh : 0 < h) (hh' : h < 2) : scRate p h ≤ 1 := by
  have h1 : max (1-p*h) (h-1) ≤ 1 := max_le (by nlinarith) (by linarith)
  have h2 : -1 ≤ max (1-p*h) (h-1) := le_trans (by linarith) (le_max_right _ _)
  unfold scRate
  nlinarith

omit [CompleteSpace E] in
lemma step_norm {x u : E} (hu : ‖u‖ ≤ ‖x‖) (hh : 0 < h) (hh' : h < 2) :
    ‖x-h • u‖ ≤ 3*‖x‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  nlinarith [norm_nonneg u]

/-- The comparison holds with the explicit error 11 ε ‖x-o‖² whenever the
gradient's linear approximation has relative error ε on the required ball. -/
theorem step_error (hh : 0 < h) (hh' : h < 2) (hn : ∀ z, 0 ≤ F.f z)
    (hf : F.f o=0) (M : Model H p) (he : 0 ≤ ε) (hl : Linearizes F o H δ ε)
    (hx : 3*‖x-o‖ < δ) :
    F.f (step F h x) ≤ scRate p h * F.f x + 11*ε*‖x-o‖^2 := by
  let y := step F h x
  let u := x-o
  let v := y-o
  let w := u-h • H u
  have hxu : ‖x-o‖ < δ := by linarith [norm_nonneg (x-o)]
  have hg : ‖F.g x‖ ≤ ‖u‖ := by simpa only [grad_zero F hn hf,sub_zero] using F.lip x o
  have hw : ‖w‖ ≤ 3*‖u‖ := step_norm (M.lip _) hh hh'
  have hv : ‖v‖ ≤ 3*‖u‖ := by
    have hv' : v = u-h • F.g x := by unfold v u y step;abel
    rw [hv']
    exact step_norm hg hh hh'
  have he' : ‖v-w‖ ≤ 2*ε*‖u‖ := by
    have hv' : v-w= -(h • (F.g x-H u)) := by unfold v w u y step;rw [smul_sub];abel
    rw [hv',norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
    exact (mul_le_mul hh'.le (hl x hxu) (norm_nonneg _) (by norm_num)).trans
      (by rw [mul_assoc])
  have h₁ : ⟪H v,v⟫-⟪H w,w⟫ ≤ 12*ε*‖u‖^2 := by
    refine (M.diff v w).trans ?_
    refine (mul_le_mul he' (show ‖v‖+‖w‖ ≤ 6*‖u‖ by linarith only [hv,hw])
      (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have h₂ : 2*F.f y-⟪H v,v⟫ ≤ 9*ε*‖u‖^2 := by
    have ht := (abs_le.mp (hl.taylor hf (x:=y) (hv.trans_lt hx))).2
    exact ht.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) he).trans
      (by exact le_of_eq (by ring)))
  have h₃ : scRate p h * (⟪H u,u⟫-2*F.f x) ≤ ε*‖u‖^2 := by
    have ht : ⟪H u,u⟫-2*F.f x ≤ ε*‖u‖^2 := by
      have H₀ := (abs_le.mp (hl.taylor hf hxu)).1
      unfold u
      linarith only [H₀]
    exact (mul_le_mul_of_nonneg_left ht (show 0 ≤ scRate p h from sq_nonneg _)).trans
      (mul_le_of_le_one_left (by positivity) (scRate_le M.pos hh hh'))
  have h₄ : ⟪H w,w⟫ ≤ scRate p h*⟪H u,u⟫ := M.energy u hh
  change F.f y ≤ scRate p h*F.f x+11*ε*‖u‖^2
  linarith only [h₁,h₂,h₃,h₄]

#print axioms step_error
end PL01

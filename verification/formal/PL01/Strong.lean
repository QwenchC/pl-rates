import PL01.Optimal
/-! Independent verification of the strongly convex comparison class.
A two-centre interpolation proof, using only global quadratic inequalities. -/
open Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def Strong (F : Smooth E) (p : ℝ) :=
  ∀ x y : E, F.f x + ⟪F.g x,y-x⟫ + p/2*‖y-x‖^2 ≤ F.f y

def TopQuad (F : Smooth E) (u : E) (H : ℝ) :=
  ∀ y : E, 2*F.f y ≤ H+‖y-u‖^2

variable {F : Smooth E} {p h t a b : ℝ} {u v : E}

lemma Strong.pl (B : Strong F p) (hp : 0 < p) {v : E} (hv : F.f v = 0) : PL F p := by
  intro x
  have h := B x v
  have hn := sq_nonneg ‖F.g x+p • (v-x)‖
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hn
  rw [hv] at h
  linarith only [hn,mul_le_mul_of_nonneg_left h hp.le]

lemma upper_quad (F : Smooth E) (x : E) :
    TopQuad F (x-F.g x) (2*F.f x-‖F.g x‖^2) := by
  intro y
  have h := (le_abs_self _).trans (F.quadratic x (y-x))
  rw [add_sub_cancel] at h
  rw [show y-(x-F.g x)=F.g x+(y-x) by abel,norm_add_sq_real]
  linarith only [h]

lemma grad_zero (F : Smooth E) (hn : ∀ y, 0 ≤ F.f y) (hv : F.f v = 0) :
    F.g v = 0 := by
  have h := upper_quad F v (v-F.g v)
  rw [sub_self,norm_zero,hv] at h
  exact norm_eq_zero.mp (by nlinarith only [h,hn (v-F.g v),norm_nonneg (F.g v)])

lemma Strong.major (B : Strong F p) (hp : p < 1) (H : TopQuad F u a) (x : E) :
    2*F.f x + ‖F.g x-(x-u)‖^2/(1-p) ≤ a + ‖x-u‖^2 := by
  let s := F.g x-(x-u)
  let w := (1-p)⁻¹ • s
  have h₁ := H (x+w)
  have h₂ := B x (x+w)
  rw [add_sub_cancel_left] at h₂
  rw [show x+w-u = (x-u)+w by abel,norm_add_sq_real] at h₁
  have h₃ : 2*F.f x + 2*⟪s,w⟫-(1-p)*‖w‖^2 ≤ a+‖x-u‖^2 := by
    rw [show s=F.g x-(x-u) from rfl,inner_sub_left]
    linarith only [h₁,h₂]
  have hh : 0 < 1-p := sub_pos.mpr hp
  have he : 2*⟪s,w⟫-(1-p)*‖w‖^2 = ‖s‖^2/(1-p) := by
    rw [show w = (1-p)⁻¹ • s from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    field_simp
    ring
  rw [add_sub_assoc,he] at h₃
  exact h₃

omit [CompleteSpace E] in
lemma shift_add {f p a b t : ℝ} {X S D : E} (hp : p < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₁ : 2*f + ‖S‖^2/(1-p) ≤ a+‖X‖^2)
    (h₂ : 2*f + ‖S+D‖^2/(1-p) ≤ b+‖X-D‖^2) :
    2*f ≤ (1-t)*a + t*b + ‖X-t • D‖^2-p/(1-p)*t*(1-t)*‖D‖^2 := by
  have hh := sq_nonneg ‖S+t • D‖
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at hh
  rw [norm_sub_sq_real,norm_add_sq_real] at h₂
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  have h : 0 < 1-p := sub_pos.mpr hp
  field_simp at h₁ h₂ ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'),mul_le_mul_of_nonneg_left h₂ ht]

lemma Strong.combine (B : Strong F p) (hp : p < 1) (H : TopQuad F u a)
    (G : TopQuad F v b) (ht : 0 ≤ t) (ht' : t ≤ 1) (y : E) :
    2*F.f y ≤ (1-t)*a + t*b + ‖y-u-t • (v-u)‖^2-p/(1-p)*t*(1-t)*‖v-u‖^2 := by
  have hg := B.major hp G y
  rw [show F.g y-(y-v)=F.g y-(y-u)+(v-u) by abel] at hg
  conv_rhs at hg => rw [show y-v=y-u-(v-u) by abel]
  exact shift_add hp ht ht' (B.major hp H y) hg

lemma Strong.step_mix (B : Strong F p) (hp : p < 1) (hn : ∀ u, 0 ≤ F.f u) (hv : F.f v = 0)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hh : 1 ≤ h) (hth : t ≤ p*h) (x : E) :
    2*F.f (step F h x) ≤ (1-h*t)*(2*F.f x-‖F.g x‖^2)+(h-1)^2*‖F.g x‖^2 := by
  let u := x-F.g x
  let D := v-u
  let g := F.g x
  let H := 2*F.f x-‖F.g x‖^2
  have G : TopQuad F v 0 := by
    have h₁ := upper_quad F v
    rw [grad_zero F hn hv,hv] at h₁
    simpa using h₁
  have hx := B.major hp G x
  have h1 : H+2*⟪g,D⟫+p/(1-p)*‖D‖^2 ≤ 0 := by
    rw [show F.g x-(x-v)=D by unfold D u;abel,show x-v=g-D by unfold D u g;abel,
      norm_sub_sq_real g D] at hx
    have hh' := sub_pos.mpr hp
    unfold H
    change 2*F.f x-‖g‖^2+2*⟪g,D⟫+p/(1-p)*‖D‖^2 ≤ 0
    field_simp at hx ⊢
    linarith only [hx]
  have h2 := B.combine hp (upper_quad F x) G ht ht' (step F h x)
  change 2*F.f (step F h x) ≤ (1-t)*H+t*0+‖step F h x-u-t • D‖^2-p/(1-p)*t*(1-t)*‖D‖^2 at h2
  rw [show step F h x-u-t • D = -((h-1) • g + t • D) by unfold step u g;module,
    norm_neg,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr hh)] at h2
  have hc : t^2 - p/(1-p)*t*(h-t) ≤ 0 := by
    have hh' := sub_pos.mpr hp
    field_simp
    linarith only [hth,mul_le_mul_of_nonneg_left hth ht]
  change 2*F.f (step F h x) ≤ (1-h*t)*H+(h-1)^2*‖g‖^2
  linarith only [h2,mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.mpr hh) ht),
    mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg ‖D‖)]

theorem Strong.bound (B : Strong F p) (hp : 0 < p) (hp' : p < 1)
    (hn : ∀ u, 0 ≤ F.f u) (hv : F.f v = 0) (hh : 0 < h) (hh' : h < 2) (x : E) :
    F.f (step F h x) ≤ scRate p h*F.f x := by
  have pl := B.pl hp hv
  unfold scRate
  rcases le_or_gt h 1 with hs|hs
  · rw [max_eq_left (by linarith only [hs,hp',mul_le_mul_of_nonneg_left hs hp.le] :
      h-1 ≤ 1-p*h),mul_comm p h]
    exact low_step hp hp' hh hs pl (hn _)
  rcases le_or_gt (h-1) (1-p*h) with h1|h1
  · rw [max_eq_left h1]
    have h2 := B.step_mix hp' hn hv (mul_pos hp hh).le (by linarith) hs.le le_rfl x
    have hx : 0 ≤ h*(2-h-p*h) := mul_nonneg hh.le (by linarith)
    linarith only [h2,mul_le_mul_of_nonneg_left (pl x) hx]
  · rw [max_eq_right h1.le]
    have h2 := B.step_mix hp' hn hv (sub_nonneg.mpr hh'.le) (by linarith)
      hs.le (by linarith) x
    linarith only [h2]

lemma strong_quad (hs : 0 ≤ a) (hs' : a ≤ 1) (h : p ≤ a) :
    Strong (quad E hs hs') p := by
  intro x y
  change a/2*‖x‖^2+⟪a • x,y-x⟫+p/2*‖y-x‖^2 ≤ a/2*‖y‖^2
  rw [real_inner_smul_left]
  have he := norm_add_sq_real x (y-x)
  rw [add_sub_cancel] at he
  linarith only [congrArg (fun s => a*s) he,mul_le_mul_of_nonneg_right h (sq_nonneg ‖y-x‖)]

theorem strong_rate (hp : 0 < p) (hp' : p < 1) (hh : 0 < h) (hh' : h < 2) :
    (∀ (F : Smooth E), Strong F p → (∀ u, 0 ≤ F.f u) → (∃ u, F.f u = 0) →
      ∀ x : E, ∀ N : ℕ, F.f ((step F h)^[N] x) ≤ scRate p h ^ N*F.f x) ∧
    (∃ (F : Smooth Plane) (x : Plane), Strong F p ∧ (∀ u, 0 ≤ F.f u) ∧
      (∃ u, F.f u = 0) ∧ 0 < F.f x ∧ ∀ N : ℕ,
        F.f ((step F h)^[N] x) = scRate p h^N*F.f x) := by
  constructor
  · rintro F B hn ⟨u,hu⟩
    exact iterate_bound (show 0 ≤ scRate p h from sq_nonneg _) (B.bound hp hp' hn hu hh hh')
  have ex : ∃ s : ℝ, p ≤ s ∧ s ≤ 1 ∧ scRate p h = (1-h*s)^2 := by
    unfold scRate
    rcases le_total (h-1) (1-p*h) with he|he
    · exact ⟨p,le_rfl,hp'.le,by rw [max_eq_left he,mul_comm p h]⟩
    · exact ⟨1,hp'.le,le_rfl,by rw [max_eq_right he];ring⟩
  obtain ⟨s,hps,hs',he⟩ := ex
  have hs := hp.trans_le hps
  let Q := quad Plane hs.le hs'
  refine ⟨Q,axes.e,strong_quad hs.le hs' hps,?_,?_,?_,?_⟩
  · intro u
    change 0 ≤ s/2*‖u‖^2
    positivity
  · exact ⟨0,by change s/2*‖(0:Plane)‖^2 = 0;simp⟩
  · change 0 < s/2*‖axes.e‖^2
    rw [axes.en]
    positivity
  · intro N
    induction N with
    | zero => simp
    | succ n ih =>
      have hh₁ (v : Plane) : Q.f (step Q h v) = scRate p h*Q.f v := by
        rw [he]
        exact quad_step hs.le hs' v h
      rw [Function.iterate_succ_apply',hh₁,ih,pow_succ',mul_assoc]
#print axioms strong_rate
end PL01

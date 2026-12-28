import PL01.Optimal
/-! Unnormalized theorem for real Hilbert spaces. The upper bound only needs
a lower bound f₀ and PL relative to f₀. The maximizing planar example attains f₀. -/
open Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {L μ γ f₀ p h : ℝ} {f : E → ℝ} {g : E → E}

structure Objective (f : E → ℝ) (g : E → E) (L μ f₀ : ℝ) : Prop where
  grad : ∀ x, HasGradientAt f (g x) x
  lip : ∀ x y, ‖g x-g y‖ ≤ L*‖x-y‖
  lower : ∀ x, f₀ ≤ f x
  pl : ∀ x, 2*μ*(f x-f₀) ≤ ‖g x‖^2

def gd (γ : ℝ) (g : E → E) (x : E) := x-γ • g x

namespace Objective
variable (B : Objective f g L μ f₀)

def normalize (hL : 0 < L) : Smooth E where
  f x := L⁻¹*(f x-f₀)
  g x := L⁻¹ • g x
  grad x := by
    have hh : HasGradientAt (fun x => f x-f₀) (g x) x :=
      hasGradientAt_iff_hasFDerivAt.mpr ((B.grad x).hasFDerivAt.sub_const f₀)
    exact grad_scale hh _
  lip x y := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left (B.lip x y) (by positivity : 0 ≤ L⁻¹)).trans
      (by rw [inv_mul_cancel_left₀ hL.ne'])

lemma normalized_pl (hL : 0 < L) : PL (B.normalize hL) (μ/L) := by
  intro x
  change 2*(μ/L)*(L⁻¹*(f x-f₀)) ≤ ‖L⁻¹ • g x‖^2
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp
  linarith only [B.pl x]

lemma normalized_nn (hL : 0 < L) (x : E) : 0 ≤ (B.normalize hL).f x :=
  mul_nonneg (inv_nonneg.mpr hL.le) (sub_nonneg.mpr (B.lower x))

lemma step_eq (hL : 0 < L) (γ : ℝ) : step (B.normalize hL) (γ*L) = gd γ g := by
  ext x
  change x-(γ*L) • L⁻¹ • g x = _
  rw [smul_smul,mul_inv_cancel_right₀ hL.ne']
  rfl

end Objective

def Valid (L μ γ : ℝ) : Prop := 0 < μ ∧ μ < L ∧ 0 < γ ∧ γ*L < 2

lemma Valid.pos (h : Valid L μ γ) : 0 < L := h.1.trans h.2.1
lemma Valid.exact (h : Valid L μ γ) : Exact (μ/L) (γ*L) (rate (μ/L) (γ*L)) :=
  exact_rate (div_pos h.1 h.pos) ((div_lt_one h.pos).mpr h.2.1) (mul_pos h.2.2.1 h.pos) h.2.2.2

/-- Upper bound for every starting point, including minimizers. -/
theorem global_upper (h : Valid L μ γ) (B : Objective f g L μ f₀) (x : E) (N : ℕ) :
    f ((gd γ g)^[N] x)-f₀ ≤ rate (μ/L) (γ*L)^N*(f x-f₀) := by
  have hh := h.exact.upper (B.normalize h.pos) (B.normalized_pl h.pos) (B.normalized_nn h.pos) x N
  rw [B.step_eq] at hh
  change L⁻¹*(f ((gd γ g)^[N] x)-f₀) ≤ rate (μ/L) (γ*L)^N*(L⁻¹*(f x-f₀)) at hh
  rw [mul_left_comm _ L⁻¹] at hh
  exact le_of_mul_le_mul_left hh (inv_pos.mpr h.pos)

lemma scale_obj (hL : 0 < L) {F : Smooth E} (pl : PL F (μ/L)) (hn : ∀ x, 0 ≤ F.f x) :
    Objective (fun x => L*F.f x) (fun x => L • F.g x) L μ 0 where
  grad x := grad_scale (F.grad x) L
  lip x y := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left (F.lip x y) hL.le
  lower x := mul_nonneg hL.le (hn x)
  pl x := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hL,sub_zero]
    have hh := pl x
    field_simp at hh
    linarith only [mul_le_mul_of_nonneg_left hh hL.le]

/-- A single objective and initial point work simultaneously for every N. -/
theorem global_sharp (h : Valid L μ γ) :
    ∃ (f : Plane → ℝ) (g : Plane → Plane) (x : Plane),
      Objective f g L μ 0 ∧ (∃ u, f u = 0) ∧ 0 < f x ∧
        ∀ N : ℕ, f ((gd γ g)^[N] x) = rate (μ/L) (γ*L)^N * f x := by
  obtain ⟨F,x,hp,hn,⟨u,hu⟩,hx,hN⟩ := (Valid.exact.{0} h).sharp
  refine ⟨_,_,x,scale_obj h.pos hp hn,⟨u,by rw [hu,mul_zero]⟩,mul_pos h.pos hx,?_⟩
  have he : gd γ (fun y => L • F.g y) = step F (γ*L) := by
    ext y
    rw [gd,step,smul_smul]
  intro N
  rw [he,hN]
  ring

/-- Actual function-gap ratios at a prescribed horizon. f₀ is required to be
the infimum. The construction works even when attainment is also required. -/
def results (L μ γ : ℝ) (N : ℕ) : Set ℝ :=
  { y | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (f : E → ℝ) (g : E → E) (f₀ : ℝ) (x : E),
    Objective f g L μ f₀ ∧ IsGLB (Set.range f) f₀ ∧ f₀ < f x ∧
      y = (f ((gd γ g)^[N] x)-f₀)/(f x-f₀) }

theorem worst_case (h : Valid L μ γ) (N : ℕ) :
    IsGreatest (results L μ γ N) (rate (μ/L) (γ*L)^N) := by
  constructor
  · obtain ⟨f,g,x,B,⟨u,hu⟩,hx,hN⟩ := global_sharp h
    refine ⟨Plane,inferInstance,inferInstance,inferInstance,f,g,0,x,B,?_,hx,?_⟩
    · exact IsLeast.isGLB ⟨⟨u,hu⟩,by rintro _ ⟨w,rfl⟩;exact B.lower w⟩
    · rw [hN,sub_zero,sub_zero,mul_div_cancel_right₀ _ hx.ne']
  · rintro _ ⟨E,instE,instI,instC,f,g,f₀,x,B,_,hx,rfl⟩
    exact (div_le_iff₀ (sub_pos.mpr hx)).mpr (global_upper h B x N)

#print axioms worst_case
#print axioms global_sharp
end PL01

import Papers.CloverRounding
import PL01.Global
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Physical
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

open Oracle Slate
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {L μ z H h b δ : ℝ} {f : E → ℝ} {g : E → E} {x₀ : E}

/-- Original hypotheses of Paper III. The lower value z need not be supplied
    with a choice of a minimizing point. -/
structure Class (f : E → ℝ) (g : E → E) (L μ z : ℝ) : Prop where
  obj : Objective f g L μ z
  convex : ConvexOn ℝ univ f
  glb : IsGLB (range f) z

lemma param (hp : 0<μ) (hu : μ<L) : μ/L∈Ioo (0:ℝ) 1 :=
  ⟨div_pos hp (hp.trans hu),(div_lt_one (hp.trans hu)).mpr hu⟩

def center (F : Smooth E) (a : E) : Smooth E where
  f x := F.f (x+a)
  g x := F.g (x+a)
  grad x := by
    have ht := (hasFDerivAt_id (𝕜:=ℝ) x).add_const a
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (F.grad (x+a)).hasFDerivAt.comp x ht
  lip x y := by simpa using F.lip (x+a) (y+a)

lemma centered (h : Lift.convexPL (μ/L) F) (a : E) :
    Lift.convexPL (μ/L) (center F a) := by
  refine ⟨?_,fun x => h.2.1 (x+a),?_,?_⟩
  · intro x y
    simpa [center] using h.1 (x+a) (y+a)
  · rintro _ ⟨y,rfl⟩
    exact h.2.2.1 (mem_range_self (y+a))
  intro b hb
  apply h.2.2.2
  rintro _ ⟨x,rfl⟩
  exact hb ⟨x-a,by simp [center]⟩

namespace Class
variable (B : Class f g L μ z) (hL : 0<L)

lemma normalized : Lift.convexPL (μ/L) (B.obj.normalize hL) := by
  refine ⟨(convex_equiv _).mpr ⟨convex_univ,?_⟩,B.obj.normalized_pl hL,?_,?_⟩
  · intro x hx y hy a b ha hb he
    change L⁻¹*(f (a • x+b • y)-z)≤a*(L⁻¹*(f x-z))+b*(L⁻¹*(f y-z))
    have h : f (a • x+b • y)≤a*f x+b*f y := B.convex.2 hx hy ha hb he
    have h' := mul_le_mul_of_nonneg_left h (inv_pos.mpr hL).le
    linear_combination h' + (L⁻¹*z)*he
  · rintro _ ⟨x,rfl⟩
    exact B.obj.normalized_nn hL x
  intro b hb
  have h : L*b+z≤z := by
    apply B.glb.2
    rintro _ ⟨x,rfl⟩
    have hx : b≤L⁻¹*(f x-z) := hb (mem_range_self x)
    linarith [(le_inv_mul_iff₀ hL).mp hx]
  exact nonpos_of_mul_nonpos_right (by linarith : L*b≤0) hL

def atOrigin (x₀ : E) := center (B.obj.normalize hL) x₀
lemma valid (x₀ : E) : Lift.convexPL (μ/L) (B.atOrigin hL x₀) :=
  centered (B.normalized hL) _
end Class

end PL01.Family.TwoQuery.Physical

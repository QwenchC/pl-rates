import Family.Slow
import Family.ELSearch
/-! Time-dependent scaled orthogonal projections. A frozen slice preserves the problem constants. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Remote
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace E] [CompleteSpace V]
variable {K p ℓ t s δ : ℝ} {x y : E}
open ContinuousLinearMap

structure Motion (E V : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace E] [CompleteSpace V] where
  W : ℝ → E →L[ℝ] V
  D : ℝ → ℝ
  wreg : ContDiff ℝ 2 W
  dreg : ContDiff ℝ 2 D
  pos : ∀ t, 0 < D t
  iso : ∀ t g, D t * ‖adjoint (W t) g‖^2=‖g‖^2

namespace Motion
variable (A : Motion E V) (F : Smooth V)

def value (t : ℝ) (x : E) := A.D t*F.f (A.W t x)
def field (t : ℝ) (x : E) := A.D t • (adjoint (A.W t) (F.g (A.W t x)))
def change (t : ℝ) (x : E) :=
  deriv A.D t * F.f (A.W t x)+A.D t*⟪F.g (A.W t x),deriv A.W t x⟫

def fn (δ : ℝ) (x : E) := A.value F (slow δ x) x
def gr (δ : ℝ) (x : E) :=
  A.field F (slow δ x) x + A.change F (slow δ x) x • slope δ x

lemma gradient (δ : ℝ) (x : E) : HasGradientAt (A.fn F δ) (A.gr F δ x) x := by
  have hs := (slope_at δ x).hasFDerivAt
  have hw := (((A.wreg.differentiable (by norm_num) _).hasDerivAt.hasFDerivAt.comp x hs).clm_apply
    (hasFDerivAt_id (𝕜:=ℝ) x))
  have hd := (A.dreg.differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt x hs
  have h := hd.mul ((F.grad _).hasFDerivAt.comp x hw)
  change HasFDerivAt (A.fn F δ) _ x
  convert! h using 1
  ext v
  simp [gr,field,change,adjoint_inner_left,InnerProductSpace.toDual_apply_apply]
  ring

lemma scale_sq (t : ℝ) (x : E) : A.D t * ‖A.W t x‖^2 ≤ ‖x‖^2 := by
  have he := A.iso t (A.W t x)
  have hh := real_inner_le_norm (adjoint (A.W t) (A.W t x)) x
  rw [adjoint_inner_left,real_inner_self_eq_norm_sq] at hh
  rcases (norm_nonneg (A.W t x)).eq_or_lt with h|h
  · rw [← h]
    simp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hh 2) (A.pos t).le
  rw [mul_pow,← mul_assoc,he] at h1
  linarith only [h1]

lemma field_sq (t : ℝ) (x : E) :
    ‖A.field F t x‖^2=A.D t*‖F.g (A.W t x)‖^2 := by
  rw [field,norm_smul,Real.norm_eq_abs,mul_pow]
  rw [sq_abs]
  linear_combination A.D t*A.iso t (F.g (A.W t x))

lemma field_lip (t : ℝ) (x y : E) :
    ‖A.field F t x-A.field F t y‖ ≤ ‖x-y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),field,field,← smul_sub,← map_sub,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (F.lip (A.W t x) (A.W t y)) 2) (A.pos t).le
  rw [← map_sub] at hh
  have hq := A.scale_sq t (x-y)
  have hu := A.iso t (F.g (A.W t x)-F.g (A.W t y))
  linear_combination hq + hh + A.D t*hu

lemma mono (hl : Strong F ℓ) (hl' : ℓ ≤ 0) (t : ℝ) (x y : E) :
    ℓ*‖x-y‖^2 ≤ ⟪A.field F t x-A.field F t y,x-y⟫ := by
  have hh := hl (A.W t x) (A.W t y)
  have hq := hl (A.W t y) (A.W t x)
  rw [← neg_sub,inner_neg_right,norm_neg] at hh
  rw [field,field,inner_sub_left,real_inner_smul_left,real_inner_smul_left,adjoint_inner_left,
    adjoint_inner_left,map_sub]
  have h1 := mul_le_mul_of_nonpos_left (A.scale_sq t (x-y)) hl'
  rw [map_sub] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left (add_le_add hh hq) (A.pos t).le]
end Motion
end PL01.Family.Remote

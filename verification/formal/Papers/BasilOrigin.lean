import Papers.BasilResult
import PL01.Global
import Family.Convex
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval.Uniform
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Trails
variable {q : Plan} {j : Jet} {a K η p : ℝ}
open Relative
open Table
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {g : E → E} {L μ z l : ℝ} {x₀ : E}

structure Given (f : E → ℝ) (g : E → E) (L μ z : ℝ) : Prop where
  pos : 0 < L
  obj : Objective f g L μ z
  convex : ConvexOn ℝ univ f
  minimum : ∃ y, f y=z

namespace Given
variable (B : Given f g L μ z)
def model (x₀ : E) (hl : 0 < l) : Smooth E :=
  View.model (B.obj.normalize B.pos) x₀ hl (LinearIsometryEquiv.refl ℝ E)

lemma admissible : Admissible (B.obj.normalize B.pos) (μ/L) 0 := by
  refine ⟨B.obj.normalized_pl B.pos,(convex_equiv _).mpr ⟨convex_univ,?_⟩,
    B.obj.normalized_nn B.pos,?_⟩
  · intro x hx y hy a b ha hb he
    change L⁻¹*(f (a • x+b • y)-z) ≤ a*(L⁻¹*(f x-z))+b*(L⁻¹*(f y-z))
    have h : f (a • x+b • y) ≤ a*f x+b*f y := B.convex.2 hx hy ha hb he
    have h' := mul_le_mul_of_nonneg_left h (inv_pos.mpr B.pos).le
    linear_combination h'+(L⁻¹*z)*he
  obtain ⟨y,hy⟩ := B.minimum
  exact ⟨y,by simp [Objective.normalize,hy]⟩

lemma valid (hl : 0 < l) : ConvexPL (μ/L) (B.model x₀ hl) := by
  have h := View.admissible hl (LinearIsometryEquiv.refl ℝ E) B.admissible x₀
  refine ⟨h.lower,h.pl,?_,?_⟩
  · rintro _ ⟨x,rfl⟩; exact h.nn x
  obtain ⟨y,hy⟩ := h.attains
  exact fun _ hb => hb ⟨y,hy⟩

lemma val (hl : 0 < l) (u : E) :
    (B.model x₀ hl).f u = L⁻¹*(f (x₀+l • u)-z)/l^2 := rfl
lemma grad (hl : 0 < l) (u : E) :
    negGrad (B.model x₀ hl) u = -(l⁻¹ • L⁻¹ • g (x₀+l • u)) := rfl
lemma normalized (hl : 0 < l) (he : l^2=(f x₀-z)/L) :
    (B.model x₀ hl).f 0=1 := by
  rw [B.val,smul_zero,add_zero,←div_eq_inv_mul,←he,div_self (pow_ne_zero 2 hl.ne')]

lemma test (hl : 0 < l) (he : l^2=(f x₀-z)/L) (q : Plan) :
    cutoff q ≤ ‖negGrad (B.model x₀ hl) 0‖ ↔
      cutoff q*√(L*(f x₀-z)) ≤ ‖g x₀‖ := by
  have hL := B.pos
  have hh : L*(f x₀-z)=(l*L)^2 := by
    rw [mul_pow,he];field_simp
  rw [B.grad,smul_zero,add_zero,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),le_inv_mul_iff₀ hl,
    le_inv_mul_iff₀ hL,hh,Real.sqrt_sq (by positivity)]
  ring_nf
end Given

end PL01.Family.Coin.Seeds.Interval.Uniform

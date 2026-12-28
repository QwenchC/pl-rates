import Papers.StrongEnvelope
/-! Paper V §8. The implementable reading uses only a function value and a noisy
gradient. The auxiliary error is contracted for the proof and is never queried. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative.OneQuery
open Module
variable {p ℓ e h α R r τ m b t : ℝ} {F : Smooth E} {x y g v u w z : E}


def strip (u x : E) := x-⟪x,u⟫ • u
def estimate (τ : ℝ) (u : E) (f : ℝ) (v : E) := strip u v+((f-1)/τ) • u

omit [CompleteSpace E] in
lemma orthogonal (hu : ‖u‖=1) (g : E) : ⟪strip u g,u⟫=0 := by
  rw [strip,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu];ring

omit [CompleteSpace E] in
lemma strip_sq (hu : ‖u‖=1) (g : E) : ‖strip u g‖^2=‖g‖^2-⟪g,u⟫^2 := by
  rw [strip,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs,real_inner_smul_right]
  ring

omit [CompleteSpace E] in
lemma strip_le (hu : ‖u‖=1) (g : E) : ‖strip u g‖ ≤ ‖g‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [strip_sq hu];exact sub_le_self _ (sq_nonneg _)

omit [CompleteSpace E] in
lemma shrink (hu : ‖u‖=1) (hτ : 0<τ)
    (hv : ‖v‖ ≤ e*(‖g‖+τ)) :
    ∃ w : E, ⟪w,u⟫=0 ∧ ‖w‖ ≤ e*‖g‖ ∧ ‖strip u v-w‖ ≤ e*τ := by
  let a := ‖g‖/(‖g‖+τ)
  have ha : 0 ≤ a := by unfold a;positivity
  have hh : 1-a=τ/(‖g‖+τ) := by unfold a;field_simp;ring
  have hs := (strip_le hu v).trans hv
  refine ⟨a • strip u v,by rw [real_inner_smul_left,orthogonal hu,mul_zero],?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    apply (mul_le_mul_of_nonneg_left hs ha).trans
    unfold a
    exact le_of_eq (by field_simp)
  rw [show strip u v-a • strip u v=(1-a) • strip u v by module,hh,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
  exact le_of_eq (by field_simp)

lemma quotient (hu : ‖u‖=1) (hτ : 0<τ) (h0 : F.f 0=1) :
    |(F.f (τ • u)-1)/τ-⟪F.g 0,u⟫| ≤ τ/2 := by
  have h := F.quadratic 0 (τ • u)
  rw [zero_add,h0,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hτ,hu,mul_one] at h
  rw [abs_le] at h ⊢
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hτ]; linarith
  rw [sub_le_iff_le_add,div_le_iff₀ hτ];linarith

theorem secant (hu : ‖u‖=1) (hτ : 0<τ) (he : 0 ≤ e)
    (h0 : F.f 0=1) (hv : ‖v-F.g (τ • u)‖ ≤ e*‖F.g (τ • u)‖) :
    ∃ w : E, ⟪w,u⟫=0 ∧ ‖w‖ ≤ e*‖F.g 0‖ ∧
      ‖estimate τ u (F.f (τ • u)) v-(F.g 0+w)‖ ≤ (3/2+e)*τ := by
  have h1 := F.lip (τ • u) 0
  rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hτ,hu,mul_one] at h1
  have h2 : ‖F.g (τ • u)‖ ≤ ‖F.g 0‖+τ := by
    linarith only [h1,norm_le_norm_sub_add (F.g (τ • u)) (F.g 0)]
  obtain ⟨w,hw,hm,hs⟩ := shrink hu hτ (hv.trans (mul_le_mul_of_nonneg_left h2 he))
  refine ⟨w,hw,hm,?_⟩
  let d := (F.f (τ • u)-1)/τ-⟪F.g 0,u⟫
  have hd : ‖d • u‖ ≤ τ/2 := by
    rw [norm_smul,Real.norm_eq_abs,hu,mul_one];exact quotient hu hτ h0
  rw [show estimate τ u (F.f (τ • u)) v-(F.g 0+w) =
    strip u (F.g (τ • u)-F.g 0)+(strip u (v-F.g (τ • u))-w)+d • u by
    simp only [estimate,strip,inner_sub_left,d];module]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) hd).trans
  linarith only [hs,(strip_le hu _).trans h1]

end Relative.OneQuery
end PL01.Family

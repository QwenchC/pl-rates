import Papers.PalmSolution
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
namespace Haven
variable (f : Haven E q ε ξ ω R)

variable {f : Haven E q ε ξ ω R}
namespace ModelAt
variable (run : f.ModelAt δ F)
include run

def size (δ R : ℝ) := 2*δ*(R+3)+2

lemma bounded (hx : F.f X ≤ 2) : ‖X‖ ≤ size δ R := by
  have hd := run.dp
  have hr := f.room.pos
  have h : ∀ w ∈ f.vault δ, -(‖X‖*(δ*(R+3)))-⟪-X,w.1⟫ ≤ w.2 := by
    rintro _ ⟨e,χ,u,hχ,hb,hu,rfl⟩
    have hv : ‖δ • χ u‖ ≤ δ*(R+3) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      apply mul_le_mul_of_nonneg_left _ hd.le
      linarith only [f.A3,hb u hu,norm_le_norm_sub_add (χ u) f.A]
    have hh := (abs_le.mp (abs_real_inner_le_norm X (δ • χ u))).2.trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    dsimp only
    rw [inner_neg_left]
    linarith only [hh,mul_nonneg (sq_nonneg u) hχ.height]
  have he := run.sol.guard _ _ h X
  rw [inner_neg_left,real_inner_self_eq_norm_sq,norm_neg] at he
  rw [size]
  by_contra! hl
  have hh : 2 < ‖X‖ := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hl
  linarith only [he,hx,hh,mul_lt_mul_of_pos_left hl (by linarith only [hh] : 0 < ‖X‖)]

end ModelAt

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family


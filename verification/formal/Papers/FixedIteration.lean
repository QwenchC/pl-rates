import Papers.FixedSlide
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

omit [CompleteSpace E]
def envelope (X Y : E) := ‖X‖+‖Y‖/2

lemma transport (hc : c ∈ Icc (0:ℝ) 1) (hp : ‖P‖ ≤ ‖X‖+r) :
    envelope (X+P+c • (Y+(2:ℝ) • P)) (Y+(2:ℝ) • P) ≤ 5*envelope X Y+4*r := by
  have hu := norm_add_le (X+P) (c • (Y+(2:ℝ) • P))
  have hs := norm_add_le Y ((2:ℝ) • P)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc.1] at hu
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hs
  unfold envelope
  linarith only [norm_add_le X P,hu,hs,hp,norm_nonneg Y,
    mul_le_mul_of_nonneg_right hc.2 (norm_nonneg (Y+(2:ℝ) • P))]

lemma first_budget (hb : b ∈ Icc (0:ℝ) 4) (ha : α+b*c ∈ Icc (0:ℝ) 3) (P : E) :
    envelope ((α+b*c) • P) (b • P) ≤ 5*‖P‖ := by
  simp only [envelope,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb.1,abs_of_nonneg ha.1]
  linarith only [mul_le_mul_of_nonneg_right hb.2 (norm_nonneg P),
    mul_le_mul_of_nonneg_right ha.2 (norm_nonneg P)]

def pot (U X R Y : E) := ⟪U,X⟫+⟪R,Y⟫
lemma adjustment (hR : R=c • A+W) (X P Y U : E) :
    pot A (X+P+c • (Y+(2:ℝ) • P)) W (Y+(2:ℝ) • P)-pot U X R Y =
      ⟪A+(2:ℝ) • R,P⟫-⟪U-A,X⟫ := by
  simp only [pot,hR,inner_add_left,inner_add_right,inner_sub_left,
    real_inner_smul_left,real_inner_smul_right]
  ring

lemma open_cost (hR : V=c • U+R) (α b : ℝ) (P : E) :
    pot U ((α+b*c) • P) R (b • P)=⟪α • U+b • V,P⟫ := by
  simp only [pot,hR,inner_add_left,real_inner_smul_left,real_inner_smul_right]
  ring

end Coin.Fixed
end PL01.Family

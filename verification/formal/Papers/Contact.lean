import Papers.SpanCost
/-! Paper III. Information from the common initial contact atom. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}

variable {P T : Law a} {g : Data E} {Q d β δ Δ η : ℝ}

namespace Coin
variable {Z Z' : Fin 3 → ℝ → E} {i j : Fin 3} {u : ℝ}


variable {f : Data E} {ζ : ℝ}

def second (g f : Data E) := ⟪(g 0).g,(g 2).g-(f 2).g⟫
def square (g : Data E) := ‖(g 0).g‖^2

omit [CompleteSpace E] in
lemma test_at (h : Walks a 0 g Z) (i j : Fin 3) :
    (g j).rest+⟪(g j).g,(g i).y-(g j).y⟫ ≤ (g i).rest := by
  have hx := h.test i 1 (right_mem_Icc.mpr zero_le_one) j
  simpa only [Site.test,zero_div,zero_mul,sub_zero,h.tip,one_pow,one_mul] using hx

namespace Coupled
variable (H : Coupled a d ζ g f Z Z')
omit [CompleteSpace E]
include H

lemma monotone (hs : 0<1+d-ζ) : ⟪(g 1).g,(g 0).g⟫ ≤ square g := by
  have h1 := test_at H.minus 0 1
  have h2 := test_at H.minus 1 0
  have h : 0 ≤ ⟪(g 1).g-(g 0).g,(g 1).y-(g 0).y⟫ := by
    rw [inner_sub_left,← neg_sub (g 0).y (g 1).y] 
    rw [inner_neg_right,inner_neg_right]
    rw [← neg_sub (g 0).y (g 1).y,inner_neg_right] at h2
    linarith only [h1,h2]
  have he : (g 1).y-(g 0).y = -((1+d-ζ) • (g 0).g) - ((g 1).g-(g 0).g) := by
    rw [Site.y,Site.y,H.left]
    abel
  rw [he,inner_sub_right,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    inner_sub_left,real_inner_self_eq_norm_sq] at h
  apply le_of_mul_le_mul_left _ hs
  unfold square
  linarith only [h,sq_nonneg ‖(g 1).g-(g 0).g‖]

lemma drop (hs : 0<1+d-ζ) (hz : 0<ζ) {A : ℝ} (hf : ‖(f 1).g‖ ≤ A) :
    (g 1).rest-(f 1).rest ≤ 2*ζ*square g + A*len g f := by
  have he := H.tips.1.2
  have hd : (g 1).y-(f 1).y=(2*ζ) • (g 0).g-diff g f := by
    rw [← H.first_diff,Site.y,Site.y,diff];abel
  have h1 : ⟪(f 1).g,(g 0).g⟫ + corr g f = ⟪(g 1).g,(g 0).g⟫ := by
    rw [corr,diff,inner_sub_right,real_inner_comm (g 0).g (g 1).g,
      real_inner_comm (g 0).g (f 1).g]
    ring
  simp only [gapAt,Site.test,zero_div,zero_mul,sub_zero,sub_self,inner_zero_right,add_zero,hd,
    inner_sub_right,real_inner_smul_right] at he
  have hn := (abs_real_inner_le_norm (f 1).g (diff g f)).trans
    (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
  unfold len
  linarith only [he,(abs_le.mp hn).1,mul_le_mul_of_nonneg_left (H.monotone hs) hz.le,
    congrArg (fun x => ζ*x) h1]

lemma model_diff (T : Law a) (u : ℝ) :
    ⟪(g 0).g,model T g u-model T f u⟫ =
      T.ψ u 1*corr g f+T.ψ u 2*second g f := by
  rw [model,model,← Finset.sum_sub_distrib,Fin.sum_univ_three]
  simp only [← smul_sub,inner_add_right,real_inner_smul_right,corr,diff,second,← H.same]
  simp

lemma atom_eq (T : Law a) (u : ℝ) :
    debt g Z 1 0 u - debt f Z' 1 0 u =
      u^2*((g 1).rest-(f 1).rest)-2*ζ*square g+(1+T.ψ u 1)*corr g f+
      T.ψ u 2*second g f+⟪(g 0).g,T.err g (Z 1) u-T.err f (Z' 1) u⟫ := by
  have he : T.err g (Z 1) u-T.err f (Z' 1) u =
      (2*ζ) • (g 0).g - diff g f - (Z 1 u-Z' 1 u) - (model T g u-model T f u) := by
    rw [Gauge.err,Gauge.err,H.minus.tip,H.plus.tip,model,model,← H.first_diff,Site.y,Site.y,diff]
    abel
  have hw : plane (g 0) (Z 1) u - plane (f 0) (Z' 1) u = ⟪(g 0).g,Z 1 u-Z' 1 u⟫ := by
    rw [← H.same,plane,plane,Site.test,Site.test]
    simp [inner_sub_right]
  rw [he,inner_sub_right,H.model_diff,inner_sub_right,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,← hw]
  unfold debt Gauge.slack square corr
  ring

lemma atom_charge (R : Profile P T d) (ha : 0<a) :
    -(atom T 0 R.V)⁻¹*pairCost P T g f Z Z' ≤ debt g Z 1 0 R.V - debt f Z' 1 0 R.V := by
  have h := (atom_le T H.plus 1 0 R.V).trans
    ((fee1 P T H.plus ha 0).trans (H.right_cost P T ha))
  have hn : debt f Z' 1 0 R.V ≤ (atom T 0 R.V)⁻¹*pairCost P T g f Z Z' :=
    (le_inv_mul_iff₀ R.first).mpr h
  linarith only [hn,nonneg H.minus 1 0 (Ico_subset_Icc_self R.mem)]

end Coupled
end Coin
end TwoQuery.Dual
end PL01.Family

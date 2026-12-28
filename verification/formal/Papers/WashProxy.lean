import Papers.WashRule
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

lemma across_map (T : Rot E) (A X : E) :
    across (act T A) (act T X)=act T (across A X) := by
  simp only [across,map_sub,map_smul,along,LinearIsometryEquiv.inner_map_map]

lemma mock_map (δ ε R : ℝ) (T : Rot E) (A X : E) :
    mock δ ε R (act T A) (act T X) =
      ((mock δ ε R A X).1,act T (mock δ ε R A X).2) := by
  have hp : positive (act T A) (act T X)=act T (positive A X) := by
    simp only [positive,along,across_map,map_add,map_smul,LinearIsometryEquiv.inner_map_map]
  have hc : clamp (act T A) (act T X) R=clamp A X R := by
    rw [clamp,clamp,hp,ratio,ratio,LinearIsometryEquiv.norm_map]
  have hg : guess (act T A) (act T X) R=act T (guess A X R) := by
    rw [guess,guess,hc,hp,map_add,map_smul]
  have he : g0 ε R (act T A) (act T X)=g0 ε R A X := by
    simp only [g0,hc,along,LinearIsometryEquiv.inner_map_map]
  simp only [mock,he,hg,←map_smul,←map_sub,LinearIsometryEquiv.norm_map]

theorem agree (run : f.ModelAt δ F) (law : Tolerance ε R ν)
    (ht : Tiny ν f.A (act T (δ⁻¹ • X))) (hh : Thin f ν (act T (δ⁻¹ • X))) :
    seen F X T=proxy δ ε R f.A X T := by
  have he := f.first_exact run law ht hh
  have hm := mock_map δ ε R T ((act T).symm f.A) (δ⁻¹ • X)
  rw [LinearIsometryEquiv.apply_symm_apply] at hm
  rw [hm,←map_smul,smul_inv_smul₀ run.dp.ne'] at he
  rw [seen,proxy]
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext h₁ ((act T).symm_apply_eq.mpr h₂)

end PL01.Family.Coin.Trails.Arc.Shield

import Papers.PollenPair
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield.Haven
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ξ ω R ν p r b : ℝ} {F : Smooth E} {f : Haven E q ε ξ ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

theorem agree (run : f.ModelAt δ F) (law : Tolerance ξ R ν)
    (ht : Tiny ν f.A (act T (δ⁻¹ • X))) (hh : Narrow f ν (act T (δ⁻¹ • X))) :
    seen F X T=proxy δ ε R f.A X T := by
  have he := f.first_exact run law ht hh
  have hm := mock_map δ ε R T ((act T).symm f.A) (δ⁻¹ • X)
  rw [LinearIsometryEquiv.apply_symm_apply] at hm
  rw [hm,←map_smul,smul_inv_smul₀ run.dp.ne'] at he
  rw [seen,proxy]
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext h₁ ((act T).symm_apply_eq.mpr h₂)

end PL01.Family.Coin.Trails.Arc.Shield.Haven

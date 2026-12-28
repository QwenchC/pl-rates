import Papers.RoofScale
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

namespace Chamber
variable (C : Chamber E ξ R)

lemma pivot (hr : 0 < R) (hy : ‖C.Y‖+ξ+2 ≤ M) (hα : 0 ≤ α) (hαc : α ≤ 1)
    (hR : 8*M ≤ α*R) (hu : u ∈ C.points) :
    ∃ W : E, C.P.starProjection W=C.Y ∧ ‖W‖ ≤ R ∧
      ‖u.1-W‖ ≤ (1+α)*‖C.P.starProjection u.1-C.Y‖ := by
  let Z := C.P.starProjection u.1
  let B := C.Pᗮ.starProjection u.1
  have hz : Z ∈ C.P := proj_mem _ _
  have hb : B ∈ C.Pᗮ := proj_mem _ _
  have he : Z+B=u.1 := starProjection_add_starProjection_orthogonal _
  have hξ := C.cell.pos
  have hm : ‖C.Y‖ ≤ M := by linarith only [hy,hξ]
  have hM : 0 ≤ M := (norm_nonneg _).trans hm
  have hzn : ‖Z‖ ≤ M := by
    have hl : ‖Z-C.Y‖^2 ≤ 2*ξ*u.2 := C.cell.size (Z,u.2) hu.1
    have hh : ‖Z-C.Y‖ ≤ ξ+2 := by
      nlinarith only [hl,hξ,sq_nonneg ξ,
        mul_le_of_le_one_right hξ (C.bounds hu).2,norm_nonneg (Z-C.Y)]
    linarith only [norm_le_norm_sub_add Z C.Y,hh,hy]
  have hbr : ‖Z‖^2+‖B‖^2 ≤ R^2 := by
    rw [←pyth hz hb,he]
    exact pow_le_pow_left₀ (norm_nonneg _) hu.2 2
  obtain ⟨γ,hγ,hf,hg⟩ := shrink_ball hr hM hbr (length_bound hzn hm) hm
    (norm_nonneg _) (norm_nonneg _) (by linarith [norm_sub_le Z C.Y])
    hα hαc hR (norm_nonneg _) (by nlinarith only [hbr,hr,sq_nonneg ‖Z‖])
  refine ⟨C.Y+γ • B,?_,?_,?_⟩
  · rw [map_add,map_smul,proj_zero hb,smul_zero,add_zero,starProjection_eq_self_iff.mpr C.axis]
  · have h : ‖C.Y+γ • B‖^2 ≤ R^2 := by
      rw [pyth C.axis (C.Pᗮ.smul_mem _ hb),norm_smul,Real.norm_eq_abs,abs_of_nonneg hγ.1]
      exact hf
    nlinarith only [h,hr]
  change ‖u.1-(C.Y+γ • B)‖ ≤ (1+α)*‖Z-C.Y‖
  rw [←he,show Z+B-(C.Y+γ • B)=Z-C.Y+(1-γ) • B by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hγ.2)]
  linarith only [hg]

end Chamber

end PL01.Family.Oracle.Ill.Roof

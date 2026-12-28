import Papers.RoofHold
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

namespace Next
variable {C : Chamber E ξ R} {D : Chamber E c R}
variable (H : Next C D e κ y)
include H

lemma trial (hu : u ∈ D.points) (hh : u.2 ≤ threshold κ y) (hl : threshold κ y ≤ 1)
    (hy : y ≤ ⟪e,u.1⟫) (hν : 0<ν) (hR : 2*ν*R ≤ y)
    (hv : v ∈ C.Pᗮ) (he : ⟪e,v⟫=-1) (hd : ‖v‖^2 ≤ 2)
    (hw : ⟪u.1,v⟫ ≤ -⟪e,u.1⟫+2*ν*‖u.1‖) :
    (u.1+(⟪e,u.1⟫-y) • v,threshold κ y) ∈ D.points := by
  have hf := ((H.iff _).mp hu).1
  apply (H.iff _).mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · change (C.P.starProjection (u.1+(⟪e,u.1⟫-y) • v),threshold κ y) ∈ C.S
    rw [map_add,map_smul,proj_zero hv,smul_zero,add_zero]
    exact C.cell.raise (C.P.starProjection u.1,u.2) hf.1 _ hh hl
  · have hd' := (mul_le_mul_of_nonneg_left hf.2 (show 0 ≤ 2*ν by positivity)).trans hR
    change ‖u.1+(⟪e,u.1⟫-y) • v‖ ≤ R
    apply le_of_sq_le_sq _ ((norm_nonneg _).trans hf.2)
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hf.2 2,
      mul_le_mul_of_nonneg_left hd (sq_nonneg (⟪e,u.1⟫-y)),
      mul_le_mul_of_nonneg_left
        (show ⟪u.1,v⟫ ≤ -⟪e,u.1⟫+y by linarith only [hw,hd']) (sub_nonneg.mpr hy)]
  simp only [inner_add_right,real_inner_smul_right,he,req,threshold]
  apply le_of_eq;ring

end Next

end PL01.Family.Oracle.Ill.Roof

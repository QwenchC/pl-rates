import Papers.RoofCell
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

lemma shrink (hu : u ∈ C.points) (hw : C.P.starProjection w=C.Y) (hn : ‖w‖ ≤ R)
    (ha : 0 ≤ a) (ha' : a ≤ 1) : (w+a • (u.1-w),a^2*u.2) ∈ C.points := by
  constructor
  · change (C.P.starProjection (w+a • (u.1-w)),a^2*u.2) ∈ C.S
    rw [map_add,map_smul,map_sub,hw]
    exact C.cell.shrink (C.P.starProjection u.1,u.2) hu.1 a ha ha'
  change ‖w+a • (u.1-w)‖ ≤ R
  rw [show w+a • (u.1-w)=(1-a) • w+a • u.1 by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ha'),abs_of_nonneg ha]
  linarith only [mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr ha'),mul_le_mul_of_nonneg_left hu.2 ha]

lemma contact (hu : u ∈ C.points) (hw : C.P.starProjection w=C.Y) (hn : ‖w‖ ≤ R)
    (h : Touch C.points u v) : 2*u.2 ≤ ⟪v,u.1-w⟫ := by
  have hh : ∀ b : ℝ, 0 ≤ b → b < 1 → (1+b)*u.2 ≤ ⟪v,u.1-w⟫ := by
    intro b hb hl
    have h1 := h _ (C.shrink hu hw hn hb hl.le)
    simp only [Oracle.price,inner_add_right,real_inner_smul_right,inner_sub_right] at h1
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
    rw [inner_sub_right]
    linarith only [h1]
  have ht : Tendsto (fun b : ℝ => (1+b)*u.2) (𝓝[<] (1:ℝ)) (𝓝 ((1+1)*u.2)) :=
    (show Continuous (fun b : ℝ => (1+b)*u.2) by fun_prop).continuousWithinAt
  have h2 := le_of_tendsto ht (b:=⟪v,u.1-w⟫) (by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with b hb
    exact hh b hb.1.le hb.2)
  norm_num at h2
  exact h2

end Chamber

end PL01.Family.Oracle.Ill.Roof

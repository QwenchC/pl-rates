import Papers.RoofHold
import Papers.WashSeeds
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Trails.Arc.Shield Relative.OneQuery.Haar Relative.OneQuery.Haar.Many

lemma direction (he : e ∈ P) (hn : ‖e‖=1) (hν : 0<ν) (hl : ν ≤ 1/2)
    (ht : Tiny ν e (P.starProjection x)) :
    ∃ d ∈ P, ⟪e,d⟫=-1 ∧ ‖d‖^2 ≤ 2 ∧ 0 ≤ ⟪x,d⟫ ∧
      ∀ w : E, ⟪w,d⟫ ≤ -⟪e,w⟫+2*ν*‖w‖ := by
  let v := P.starProjection x
  by_cases hv : v=0
  · refine ⟨-e,P.neg_mem he,?_,?_,?_,?_⟩
    · rw [inner_neg_right,real_inner_self_eq_norm_sq,hn,one_pow]
    · rw [norm_neg,hn];norm_num
    · rw [real_inner_comm,←component (P.neg_mem he),show P.starProjection x=0 from hv,
        inner_zero_right]
    intro w
    rw [inner_neg_right,real_inner_comm]
    exact le_add_of_nonneg_right (by positivity)
  let r := ray v
  let t := ⟪e,r⟫
  let u := r-t • e
  have hr : ‖r‖=1 := ray_unit hv
  have ha : ⟪e,u⟫=0 := by
    rw [show u=r-t • e by rfl,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one,sub_self]
  have hb : ‖u‖^2=1-t^2 := by
    rw [show u=r-t • e by rfl,norm_sub_sq_real,real_inner_smul_right,real_inner_comm e r,
      norm_smul,Real.norm_eq_abs,hn,mul_one,sq_abs,hr]
    unfold t
    ring
  have hu : u ∈ P := P.sub_mem (P.smul_mem _ (proj_mem P x)) (P.smul_mem t he)
  have ht' : |t| ≤ ν := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
    rw [←abs_norm v,←abs_mul,mul_comm,←real_inner_smul_right,ray_restore]
    rw [abs_norm];exact ht
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht' 2
  rw [sq_abs] at hs
  let d := -e+(2*ν) • u
  have hd : d ∈ P := P.add_mem (P.neg_mem he) (P.smul_mem _ hu)
  refine ⟨d,hd,?_,?_,?_,?_⟩
  · unfold d
    rw [inner_add_right,inner_neg_right,real_inner_smul_right,ha,
      real_inner_self_eq_norm_sq,hn];ring
  · unfold d
    rw [norm_add_sq_real,norm_neg,hn,real_inner_smul_right,inner_neg_left,ha,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    linarith only [mul_le_of_le_one_right (sq_nonneg (2*ν))
      (show ‖u‖^2 ≤ 1 by linarith [sq_nonneg t]),pow_le_pow_left₀ hν.le hl 2]
  · rw [real_inner_comm,←component hd,show P.starProjection x=‖v‖ • r from (ray_restore _).symm,
      real_inner_smul_right]
    apply mul_nonneg (norm_nonneg _)
    unfold d
    rw [inner_add_left,inner_neg_left,real_inner_smul_left,show u=r-t • e by rfl,
      inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hr]
    change 0 ≤ -t+2*ν*(1^2-t*t)
    linarith only [(abs_le.mp ht').2,hν,
      mul_le_mul_of_nonneg_left (hs.trans (pow_le_pow_left₀ hν.le hl 2)) hν.le]
  intro w
  unfold d
  rw [inner_add_right,inner_neg_right,real_inner_comm e w,real_inner_smul_right]
  have hu' : ‖u‖ ≤ 1 := by nlinarith only [hb,sq_nonneg t]
  linarith only [mul_le_mul_of_nonneg_left ((real_inner_le_norm w u).trans
    (mul_le_of_le_one_right (norm_nonneg w) hu')) (show 0≤2*ν by positivity)]

end PL01.Family.Oracle.Ill.Roof

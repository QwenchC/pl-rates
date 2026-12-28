import Papers.RoofDirection
import Papers.RoofTrial
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Trails.Arc.Shield Relative.OneQuery.Haar Relative.OneQuery.Haar.Many

namespace Next
variable {C : Chamber E ξ R} {D : Chamber E c R}
variable (H : Next C D e κ y)
include H

theorem height (hy : 0<y) (hl : threshold κ y ≤ 1)
    (hν : 0 < ν) (hn : ν ≤ 1/2) (hR : 2*ν*R ≤ y)
    (ht : Tiny ν e (C.Pᗮ.starProjection x)) :
    threshold κ y-y*(2*ν*R) ≤ (D.opt x).2 := by
  let u := D.opt x
  have hu : u ∈ D.points := D.mem x
  have hr := (norm_nonneg _).trans hu.2
  have hb := tangent_line H.pos ((H.iff _).mp hu).2
  obtain ⟨v,hv,he,hd,hx,hw⟩ := direction H.perp H.unit hν hn ht
  by_contra! ha
  change u.2 < _ at ha
  have hh : u.2 ≤ threshold κ y := by linarith only [ha,show 0 ≤ y*(2*ν*R) by positivity]
  have hz : y+2*ν*R < ⟪e,u.1⟫ := by
    apply lt_of_mul_lt_mul_left _ hy.le
    linarith only [ha,hb]
  have h1 : y < ⟪e,u.1⟫ := by linarith only [hz,show 0 ≤ 2*ν*R by positivity]
  have ht' := H.trial hu hh hl h1.le hν hR hv he hd (hw u.1)
  have h2 : u.2+⟪x-u.1,u.1+(⟪e,u.1⟫-y) • v-u.1⟫ ≤ threshold κ y :=
    touch_iff.mp (D.support x) _ ht'
  rw [add_sub_cancel_left,real_inner_smul_right,inner_sub_left] at h2
  have h3 : y < ⟪x,v⟫-⟪u.1,v⟫ := by
    linarith only [hz,hx,hw u.1,mul_le_mul_of_nonneg_left hu.2 (show 0≤2*ν by positivity)]
  linarith only [h2,hb,mul_lt_mul_of_pos_left h3 (sub_pos.mpr h1)]

end Next

end PL01.Family.Oracle.Ill.Roof

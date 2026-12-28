import Papers.RoofDirection
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Trails.Arc.Shield Relative.OneQuery.Haar Relative.OneQuery.Haar.Many

lemma tiny_proj (he : e ∈ P) (hν : 0<ν) (ht : Tiny ν e (P.starProjection x))
    (hx : ‖x‖ ≤ R) : |⟪e,x⟫| ≤ ν*R := by
  have h1 : ‖P.starProjection x‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have h2 := pyth (proj_mem P x) (proj_mem Pᗮ x)
    rw [starProjection_add_starProjection_orthogonal] at h2
    linarith only [h2,sq_nonneg ‖Pᗮ.starProjection x‖]
  rw [←component he]
  exact le_trans ht (mul_le_mul_of_nonneg_left (h1.trans hx) hν.le)

namespace Next
variable {C : Chamber E ξ R} {D : Chamber E c R}
variable (H : Next C D e κ y)
include H

theorem output (hy : 0<y) (hl : floorVal κ y ≤ 1)
    (hν : 0 < ν) (ht : Tiny ν e (C.Pᗮ.starProjection x)) :
    floorVal κ y-y*ν*(R+2) ≤ D.fn.f x := by
  let u := D.opt x
  have hu : u ∈ D.points := D.mem x
  have hr := (norm_nonneg _).trans hu.2
  have hb := tangent_line H.pos ((H.iff _).mp hu).2
  rw [D.val]
  change _ ≤ u.2+‖x-u.1‖^2/2
  by_cases hx : ‖x‖ ≤ R+2
  · have ht' := (le_abs_self _).trans (tiny_proj H.perp hν ht hx)
    have h1 := real_inner_le_norm e (u.1-x)
    rw [inner_sub_right,H.unit,one_mul,norm_sub_rev] at h1
    unfold threshold at hb
    unfold floorVal
    linarith only [hb,sq_nonneg (‖x-u.1‖-y),mul_le_mul_of_nonneg_left h1 hy.le,
      mul_le_mul_of_nonneg_left ht' hy.le]
  have h2 : 2 ≤ ‖x-u.1‖ := by linarith only [hx,norm_le_norm_sub_add x u.1,hu.2]
  linarith only [hl,show 0 ≤ y*ν*(R+2) by positivity,(D.bounds hu).1,
    pow_le_pow_left₀ (by norm_num) h2 2]

lemma keep (hy : 0<y) (hν : 0<ν) (hq : q ≤ (C.opt x).2)
    (hs : (req κ y+ν*R)^2 ≤ 2*κ*q)
    (ht : Tiny ν e (C.Pᗮ.starProjection (C.opt x).1)) :
    response D.fn x=response C.fn x ∧ D.opt x=C.opt x := by
  have hk := H.pos
  have hh := tiny_proj H.perp hν ht (C.mem x).2
  apply H.same
  rw [←sq_abs]
  apply le_trans _ (hs.trans (mul_le_mul_of_nonneg_left hq (by positivity)))
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add (le_of_eq (abs_of_pos
    (show 0<req κ y by unfold req;positivity))) hh)

end Next

end PL01.Family.Oracle.Ill.Roof

import Papers.TwoMinima
import Papers.NoisyTilt
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

variable [FiniteDimensional ℝ E] [CompleteSpace E]

open Ties
omit [CompleteSpace E] in
lemma scaled_projection {u : E × ℝ} (hu : u∈(O.tail D 1).K)
    {T : E} (ht : T∈(O.tail D 1).C.V) :
    cos O.C.turn * ‖(O.tail D 1).endPt-u.1‖ ≤ ⟪T,(O.tail D 1).endPt-u.1⟫ := by
  obtain ⟨v,hv,rfl⟩ := O.L.cut_subset (O.C.cutTail D 1) hu
  have hc := Ties.secant O.C D hv ht
  rw [tail,O.L.end_at]
  simp only [pack,← smul_sub,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos O.L.pos]
  linarith only [mul_le_mul_of_nonneg_left hc O.L.pos.le]

lemma strict_point {i : ℕ} (hi : i≤1)
    (C : Cloud (O.tail D 1).trace.lift (O.tail D 1).endPt u) :
    2*O.val i < ‖O.point D i-(O.tail D 1).endPt‖^2 := by
  rw [← (O.finite_hit D hi).2]
  apply cloud_strict C
  change ‖(O.finite D 1).g (O.point D i)‖^2 < 2*(O.finite D 1).f (O.point D i)
  rw [(O.finite_hit D hi).1,(O.finite_hit D hi).2,← O.price D]
  have ha := κ.ha
  have hr := O.C.rpos
  linarith only [show 0<(r^i)^2/(2*κ.a) by positivity]

lemma scaled_contact (hm : 0 < κ.m)
    
    (hx : 0 < (O.finite D 1).f x)
    (he : ‖(O.finite D 1).g x‖^2 ≤ 2*κ.p*(O.finite D 1).f x) :
    ‖(O.finite D 1).g x - (x-(O.tail D 1).endPt)‖^2 <
      (1-κ.p)*‖x-(O.tail D 1).endPt‖^2 := by
  have ht := O.tilt hm
  let S := O.tail D 1
  let M := S.trace.lift
  let u := M.pt x
  let g := M.grad x
  have ha := κ.ha
  have hp : 0 < ‖g‖^2 :=
    (mul_pos (mul_pos (by norm_num) κ.pl_pos) hx).trans_le (S.trace.objective_pl x)
  have h1 : ‖g‖^2 ≤ 2*κ.a*energy κ.m u := by
    change ‖g‖^2 ≤ 2*(κ.a/(1+κ.a))*(energy κ.m u+‖g‖^2/2) at he
    field_simp at he
    linarith only [he]
  obtain ⟨k,hk,T,hT,hn,hu,hg⟩ := identify S hm (M.mem x) (M.support x) h1
  change u.1 = k.1 at hu
  change g = -(k.2 • T) at hg
  have h0 := S.nonneg hk
  have hnorm : ‖g‖=k.2 := by
    rw [hg,norm_neg,norm_smul,Real.norm_eq_abs,hn,abs_of_nonneg h0,mul_one]
  have hw : 0 < k.2 := by nlinarith
  have hs := (S.chord hT hk S.end_mem h0).1
  simp only [sub_zero] at hs
  rw [norm_sub_rev] at hs
  have hi : cos O.C.turn*k.2*‖k.1-S.endPt‖ ≤ ⟪g,k.1-S.endPt⟫ := by
    rw [hg,inner_neg_left,real_inner_smul_left,norm_sub_rev,
      show k.1-S.endPt = -(S.endPt-k.1) by abel,inner_neg_right]
    linarith only [mul_le_mul_of_nonneg_left (O.scaled_projection D hk hT) h0]
  have hv : x-S.endPt = g+(k.1-S.endPt) := by rw [← hu];change _=x-u.1+_;abel
  change ‖g-(x-S.endPt)‖^2 < (1-κ.p)*‖x-S.endPt‖^2
  rw [hv]
  exact angular_room ht hw hs hi hnorm ha


end Orbit

end Relative.ScalePath
end PL01.Family

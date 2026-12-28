import Papers.JuniperCosts
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' η D : ℝ}
namespace Delta.Data.Good
variable (H : Y.Good)
include H

lemma depth_bound (he : 1+k^2≤Y.energy) : Y.row.r≤Pattern.depth k Y.z := by
  have hz := H.z
  have hp := Pattern.depth_pos k hz
  apply (sq_le_sq₀ H.posr.le hp.le).mp
  rw [← one_div_le_one_div (sq_pos_of_pos hp) (sq_pos_of_pos H.posr),depth_eq,H.r_sq,Y.r_inv,H.z2]
  exact add_le_add_left he _

lemma straight (P : Y.Place u y d) (he : 1+((1-u)/y)^2≤Y.energy)
    (hd : Y.S≤d+u) : Y.Hold u y d :=
  ⟨0,_,(P.free H).straight₁ ⟨H.posr.le,H.depth_bound he⟩,
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hd)⟩

lemma final_base (P : Y.Place u y (Y.S-u)) (he : 1+((1-u)/y)^2≤Y.energy)
    (J : Y.Ready) :
    let k := (1-u)/y
    let T := port k (width k) (Pattern.depth k Y.z)
    Planar.Base (Y.e^2) Y.row.R Y.row.r (1+(Y.S-u)) u y Y.z Y.row.terminalRadius
      (track (Y.e^2) Y.row.R tip₀ T) (track (Y.e^2) Y.row.r (tip₁ (Y.S-u) u y) T) := by
  have hs := (P.free H).second (P.small H)
  rw [Pattern.depth] at hs
  have hq : bill Y.z (width ((1-u)/y)) Y.row.r=0 :=
    bill_zero H.z (width_pos _) ⟨H.posr.le,H.depth_bound he⟩
  rw [hq] at hs
  exact (P.tests J (J:=0) (by simp)).base (P.first J) hs (sq_pos_of_pos H.pos) P.side
    J.1.root.last_cost
end Delta.Data.Good

end PL01.Family.TwoQuery.Slate

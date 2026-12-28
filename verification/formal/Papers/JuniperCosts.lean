import Papers.JuniperPlace
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' η D : ℝ}
namespace Delta.Data.Place
variable (P : Y.Place u y d) (H : Y.Ready)
include P H

lemma price : Y.r2/2≤Y.row.R^2/2-bill Y.z (width ((1-u)/y)) Y.row.R := by
  have h := H.1
  refine (h.cheap H.2.2).trans ?_
  exact sub_le_sub_left (bill_mono h.z h.width0 (P.wide h.toGood) Good.posR.le) _
lemma tests {J : ℝ} (hc : J≤Y.e^2*(d+u-Y.S)) :
    Needs (Y.e^2) Y.row.R Y.row.r d u y (Y.r2/2) 0
      (bill Y.z (width ((1-u)/y)) Y.row.R) J 0 := by
  have hs : scale (Y.e^2) Y.row.R Y.row.r=Y.S := H.1.frame.sc
  refine ⟨?_,?_,?_,?_⟩
  · rw [merit,hs,P.cost,zero_div];linarith
  · linarith [P.price H]
  · rw [H.1.r_sq];linarith
  rw [Pattern.offset,hs]
  exact sub_nonneg.mpr ((div_le_iff₀ (sq_pos_of_pos H.1.pos)).mpr (by linarith))

lemma first :
    First u y Y.z Y.row.R 0 (bill Y.z (width ((1-u)/y)) Y.row.R)
      (port ((1-u)/y) (width ((1-u)/y)) (Pattern.depth ((1-u)/y) Y.z)) :=
  (P.free H.1.toGood).initial ⟨Good.posR.le,P.enough H.1.toGood⟩

lemma get_base (h : Y.Hold u y d) :
    ∃ T U, Planar.Base (Y.e^2) Y.row.R Y.row.r (1+d) u y Y.z Y.row.terminalRadius T U := by
  obtain ⟨J,U,hU,hJ⟩ := h
  exact ⟨_,_,(P.tests H hJ).base (P.first H) hU (sq_pos_of_pos H.1.pos) P.side H.1.root.last_cost⟩

lemma cover (h : Y.Hold u y d) :
    Planar.covered (Y.e^2) Y.row.R Y.z Y.row.terminalRadius (1+d) := by
  obtain ⟨_,_,hh⟩ := P.get_base H h
  exact ⟨Y.row.r,u,y,_,_,hh⟩
end Delta.Data.Place

end PL01.Family.TwoQuery.Slate

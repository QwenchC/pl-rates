import Papers.JuniperLocations
import Papers.JuniperStraight
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' η D : ℝ}
namespace Delta.Data
variable (Y : Data)

def lenT (u : ℝ) := √(Y.endT u^2+1/Y.z^2)
end Delta.Data
namespace Delta.Data.Good
variable (H : Y.Good)
include H

lemma lenT_pos (u : ℝ) : 0<Y.lenT u :=
  Real.sqrt_pos.mpr (add_pos (sq_pos_of_pos (H.endT_pos _)) (one_div_pos.mpr (sq_pos_of_pos H.z)))
lemma lenT_sq (u : ℝ) : Y.lenT u^2=Y.endT u^2+1/Y.z^2 := Real.sq_sqrt (Real.sqrt_pos.mp (H.lenT_pos _)).le
lemma terminal_at (u : ℝ) : Y.row.r=Pattern.reach (√(Y.lin u)) (Y.lenT u) := by
  apply Eq.symm
  apply reach_eq (Real.sqrt_pos.mpr (H.lin_pos _)) H.posr
  rw [Real.sq_sqrt (H.lin_pos u).le,H.lenT_sq,H.r_sq,Y.r_inv,H.z2,H.endT_sq];ring

lemma east (hu : u∈Icc (0:ℝ) Y.stop) (hb : u<Y.lin u) (he : 0≤Y.eta u) :
    let y := √(Y.sqy u)
    let k := (1-u)/y
    East u y Y.z k (Pattern.depth k Y.z) (√(Y.lin u)) (Y.cos u) (Y.wid u) (Y.top u)
      (Y.endT u) (Y.lenT u) (Y.lenT u) Y.row.r := by
  have P := H.earlyPlace hu
  have h := H.lin_pos u
  refine ⟨(P.free H).toHub,Real.sqrt_pos.mpr h,?_,?_,?_,H.wid_pos u,?_,(H.endT_pos _).le,
    H.orderT hb he,H.lenT_pos _,H.lenT_sq _,(H.lenT_pos _).le,le_rfl,H.terminal_at u⟩
  · rw [Real.sq_sqrt h.le,Real.sq_sqrt (H.sqy_pos u).le,Y.sqy_eq];ring
  · rw [Data.cos,Real.sqrt_div (H.sqy_pos u).le]
  · rw [Real.sq_sqrt h.le,Data.top,div_mul_cancel₀ _ (H.cos_pos u).ne'];ring
  rw [H.wid_sq,one_div_one_div,Real.sq_sqrt h.le,H.z2]

lemma early_hold (J : Y.Low) (hu : u∈Icc (0:ℝ) Y.stop) :
    Y.Hold u (√(Y.sqy u)) (Y.touch u) := by
  by_cases he : 0≤Y.eta u
  · obtain ⟨hb,hG⟩ := J u hu he
    have hT := (H.east hu hb he).pair_only
    rw [← H.cost hb] at hT
    refine ⟨Y.costG u,_,hT,?_⟩
    rw [Data.extra] at hG
    rw [Data.touch]
    unfold Data.stop at hG
    linarith
  apply H.straight
  · exact H.earlyPlace hu
  · rw [div_pow,Real.sq_sqrt (H.sqy_pos u).le, sq]
    exact (sub_nonpos.mp (le_of_not_ge he))
  unfold Data.touch
  have h := hu.2
  unfold Data.stop at h;linarith
end Delta.Data.Good

end PL01.Family.TwoQuery.Slate

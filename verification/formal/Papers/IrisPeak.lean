import Papers.IrisData
import Papers.HazelSmall
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' P T η D : ℝ}

open Plane
namespace Delta.Data
structure Small (Y : Data) : Prop where
  start : Y.x<1/100
  side : 139/100<Y.ang2 Y.x
  upper : Y.S<18/25
  high : 39/5<Y.height
  cc : 7/5<Y.cc
  loss : Y.e*Y.height<3/125
  init : 1/100<Y.factor Y.x
  base : ∀ t, |t|≤1 → 1/160<Y.fp t
  lo : 1/432<deriv Y.fp 0
  hi : deriv Y.fp 0<1/360
  diff : DifferentiableAt ℝ Y.fp 0
  cap : ∀ t, |t|≤1 → 0≤Y.hullP t-Y.hullP 0-t*deriv Y.hullP 0

theorem to_small (H : Peak (runs profile Y.vals)) : Y.Small := by
  have h {i : ℕ} (hi : i<8) := H.pos i hi 0 (by simp)
  exact ⟨sub_pos.mp (h (show 0<8 by decide)),sub_pos.mp (h (show 1<8 by decide)),
    sub_pos.mp (h (show 2<8 by decide)),sub_pos.mp (h (show 3<8 by decide)),
    sub_pos.mp (h (show 4<8 by decide)),sub_pos.mp (h (show 5<8 by decide)),
    sub_pos.mp (h (show 6<8 by decide)),fun t ht => sub_pos.mp (H.pos 7 (by decide) t ht),
    H.lo,H.hi,H.diff,H.incline⟩
end Delta.Data

end PL01.Family.TwoQuery.Slate

import Papers.MapleCapacity
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {P : Node} {F : ℝ → Node}
namespace Node.Good
variable (H : X.Root) (G : P.Good X.z)
include H G

variable {s : ℝ}
omit G in
lemma margin : 0≤P.margin X s ↔ pointFee P.x X.α P.k s≤P.room X (P.d X) := by
  rw [Node.margin,sub_nonneg,div_le_iff₀ H.pos,Node.room,Node.free,mul_comm X.a]
omit G in
lemma vacant : 0≤P.free X ↔ 0≤P.room X (P.d X) :=
  (mul_nonneg_iff_of_pos_left H.pos).symm
lemma regular (hs : s≤1/X.z) (hn : s<0 → X.α≤P.k)
    (hl : X.α≤cornerLength P.k s) (hm : 0≤P.margin X s) (hf : 0≤P.balance X s) :
    P.first X (P.d X) :=
  (G.free.corrected hs hn H.alpha.le hl).relax ((margin H).mp hm) (sub_nonneg.mp hf)
lemma bare (hl : cornerLength P.k s≤X.α)
    (hm : 0≤P.free X) (hf : bill X.z (Pattern.width P.k) X.R≤X.R2/2-X.q) :
    P.first X (P.d X) :=
  (G.free.shortened ((cornerLength_ge _ _).trans hl)).relax ((vacant H).mp hm) hf

lemma drop_fee (hm : 0≤P.margin X s) : 0≤P.free X :=
  (vacant H).mpr ((fee_pos G.front.le H.alpha (cornerLength_pos G.k _)).trans ((margin H).mp hm))

lemma replace (hk : X.k≤X.α) (hm : 0≤P.comparison X s)
    (hl : X.α≤cornerLength P.k s) : 0≤P.margin X s := by
  have h := fee_mono G.front.le H.alpha.le (cornerLength_pos G.k s) hl
    (show cornerLength P.k s≤X.α+cornerLength P.k s-X.k by linarith)
  exact sub_nonneg.mpr ((div_le_div_of_nonneg_right h H.pos.le).trans (sub_nonneg.mp hm))
lemma omit_fee (hk : X.k≤X.α) (hm : 0≤P.comparison X s) :
    0≤P.free X :=
  (div_nonneg (fee_pos G.front.le H.alpha
    (by linarith [cornerLength_pos G.k s] : 0<X.α+cornerLength P.k s-X.k)) H.pos.le).trans
      (sub_nonneg.mp hm)
end Node.Good

end PL01.Family.TwoQuery.Slate.Motion

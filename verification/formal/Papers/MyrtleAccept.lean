import Papers.MyrtleRefund
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {P : Sample Y} {s t u v : ℝ}

namespace Sample
def Funded (P : Sample Y) (s : ℝ) :=
  0≤P.merit s ∨ P.cap s<0 ∧ 0≤P.free

structure Safe (P : Sample Y) (s : ℝ) : Prop where
  regular : P.Proper
  head : P.t≤P.τ
  tail : P.β≤P.l
  endPt : s≤1/Y.z
  turn : 0<P.turn s
  funded : P.Funded s
  possible : s<0 → Y.alpha≤P.k
  balance : P.cap s<0 ∨ 0≤P.balance s
  refund : 0<P.cap s ∨ 0<P.rest ∨ (0<1/Y.z-P.lower ∧ 0<P.extra)

namespace Safe
variable (H : Y.Good) (T : (Y.row off).Root) (M : P.Safe s)
include H T M
lemma price : 0≤P.free := by
  rcases M.funded with h|h
  · rw [M.regular.merit H off] at h
    rw [M.regular.free H off]
    exact M.regular.good.drop_fee T h
  exact h.2

lemma first : P.node.first (Y.row off) (P.node.d (Y.row off)) := by
  have h := M.regular
  rcases lt_or_ge (P.cap s) 0 with hl|hl
  · have he := sub_neg.mp (by simpa only [Proper.cap] using hl :
        cornerLength P.node.k s-Y.alpha<0)
    have hn := M.price H T
    rw [h.free H off] at hn
    have hp : Y.q≤Y.R2/2 := by
      have h₁ : 0≤Y.J2 := H.J2 ▸ gap_pos H.b H.l0 H.beta
      have h₂ := H.pos
      have h₃ := H.S
      rw [Alpha.Data.q,Alpha.Data.R2]
      linarith [mul_pos h₃ (mul_pos (mul_pos h₂ h₂) two_pos)]
    have hk : P.k≤Y.alpha := by rw [Proper.k];exact (cornerLength_ge _ s).trans he.le
    have hc := h.cut H off hp hk (M.refund.resolve_left (not_lt.mpr hl.le))
    exact h.good.bare T he.le hn hc
  · have hx := M.funded.resolve_right (fun t => not_lt.mpr hl t.1)
    have hb := M.balance.resolve_left (not_lt.mpr hl)
    have hn := M.possible
    rw [h.merit H off] at hx
    rw [h.balance H off M.turn] at hb
    simp only [Proper.k] at hn
    rw [Proper.cap,sub_nonneg] at hl
    exact h.good.regular T M.endPt hn hl hx hb

lemma showAt : P.node.showAt (Y.row off) (P.node.d (Y.row off)) :=
  M.regular.good.take T ⟨M.regular.top.le,M.head.trans_eq (Proper.τ _)⟩ M.regular.bound
    (M.tail.trans_eq M.regular.length) M.regular.fixed (M.first H T)
end Safe
end Sample

end PL01.Family.TwoQuery.Slate.Motion

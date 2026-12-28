import Papers.NettleEnd
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {t s u v x : ℝ} {b : Bool}
namespace Slide
variable (H : Y.Good)
include H

omit H in
lemma step (Y : Alpha.Data) (b : Bool) :
    (Way.shoulder b).step Y 1=
      {LocalParam.start Y with shift:=0-Way.reachStep b} := by
  cases b <;> simp [Way.shoulder,Way.step,Way.jump,Way.dist,LocalParam.start]
lemma fold (b : Bool) : (Way.shoulder b).path Y 1=node Y (Y.x+Way.reachStep b) := by
  rw [Way.path,step]
  let Q := {LocalParam.start Y with shift:=0-Way.reachStep b}
  have h : Q.point Y=Node.mk (Y.x-(0-Way.reachStep b)) ((LocalParam.start Y).point Y).B
     ((LocalParam.start Y).point Y).β ((LocalParam.start Y).point Y).t := rfl
  rw [h,LocalParam.to_origin H false,show Y.x-(0-Way.reachStep b)=Y.x+Way.reachStep b by ring];rfl

lemma end_act (h : ((Way.shoulder b).row Y 1).Safe s) :
    (Way.shoulder b).act Y 1=act Y (Way.reachStep b) 0 := by
  let Q := (Way.shoulder b).path Y 1
  have he : Q.t≤Q.τ := h.head.trans_eq (Sample.Proper.τ _)
  have hl : Q.β≤Q.l Y.z := h.tail.trans_eq h.regular.length
  rw [Way.act,act,path,first,← fold H]
  exact (Node.Good.keep (X:=Y.row false) he hl).symm

lemma end_bill (h : ((Way.shoulder b).row Y 1).Safe s) (hs : s≤0)
    (hk : Y.alpha<((Way.shoulder b).row Y 1).k) : Enough Y (Y.x+Way.reachStep b) := by
  have h₀ := h.regular
  let Q := (Way.shoulder b).path Y 1
  have ht : Y.alpha<Q.k := hk.trans_eq (Sample.Proper.k _)
  have hp : Y.alpha<cornerLength Q.k s := ht.trans_le (cornerLength_ge _ _)
  have hq := h.balance.resolve_left (by
    rw [Sample.Proper.cap]
    exact not_lt.mpr (sub_nonneg.mpr hp.le))
  rw [h₀.balance H false h.turn] at hq
  have ha : westFee Y.z Y.alpha Q.k s≤Y.R2/2-Y.q := sub_nonneg.mp hq
  have hb := (cost_falling H.z h₀.good.k ⟨H.alpha.le,ht.le⟩ hs).trans ha
  unfold Enough
  rw [← fold H]
  change bill Y.z (Pattern.width Q.k) (Pattern.reach 1 Y.alpha)≤_
  rw [bill_second H.z (width_pos Q.k) ⟨H.alpha.le,ht.le⟩ rfl]
  rw [westFee,cornerLength_zero h₀.good.k.le] at hb
  exact hb
end Slide

end PL01.Family.TwoQuery.Slate.Motion

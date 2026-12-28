import Papers.NettleWidth
import Papers.NettleRelease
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

lemma budget (off : Bool) (hx : x∈Icc Y.x Y.B) {m : ℝ}
    (hc : charge (atX Y x) m) :
    (1-x)*bill (1/(node Y x).k) 1 (Y.row off).R≤Y.e^2*m := by
  have hg := valid H hx
  have hp := sq_pos_of_pos H.pos
  rcases hc with h|⟨hk,h⟩
  · rw [Raw.a_eq,(proper H hx).f₀ H,sub_nonneg,div_le_iff₀ hp,mul_comm m] at h
    exact hg.free.raise H.alpha h
  rw [Sample.Proper.k] at hk
  have h₀ : bill (1/(node Y x).k) 1 (Y.row off).R=0 := by
    apply bill_zero (one_div_pos.mpr hg.k) one_pos
    rw [one_div_one_div]
    exact ⟨(reach_pos one_pos _).le,reach_anti one_pos hg.k.le hk⟩
  rw [h₀,mul_zero]
  exact mul_nonneg hp.le h

lemma payment (T : (Y.row off).Root) (hx : x∈Icc Y.x Y.B)
    (hc : sideTest (atX Y x)) :
    (1-x)*bill (1/(node Y x).k) 1 (Y.row off).R≤
        (node Y x).room (Y.row off) ((node Y x).paid (Y.row off)) := by
  rcases le_total 0 (atX Y x).near with h|h
  · have hq := budget H off hx (hc.1.resolve_left (not_lt.mpr h))
    rw [Sample.near,sub_nonneg,Sample.Proper.τ] at h
    have hh : (node Y x).t≤(node Y x).τ := h
    rw [Node.Good.keep hh (H.l.trans_eq (fixed_length H x).symm)]
    rw [(proper H hx).free H off] at hq
    exact hq
  exact (budget H off hx (hc.2.resolve_left (not_lt.mpr h))).trans (lesser H hx off T h)

omit H in
lemma case_cap {P : Sample Y} {m : ℝ} (h : P.Proper) (hs : 0< m-P.f₀ 0/Raw.a Y ∨
    P.cap 0<0 ∧ 0< m) : charge P m := by
  rcases hs with hs|⟨he,ht⟩
  · exact .inl hs.le
  rw [Sample.Proper.cap,cornerLength_zero h.good.k.le,sub_neg] at he
  exact .inr ⟨(Sample.Proper.k _).trans_le he.le,ht.le⟩
end Slide

end PL01.Family.TwoQuery.Slate.Motion

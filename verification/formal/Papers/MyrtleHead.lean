import Papers.MyrtleVary
import Papers.MyrtleGamma
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {M : Way} {c a t s : ℝ} {b : Bool}
namespace Way

lemma thru (H : Y.Good) (T : (Y.row off).Root) (J : feasible Y M a) :
    Through (Y.row off) (M.path Y) (M.act Y) 1 := by
  apply via (X:=Y.row off) (F:=M.path Y) zero_le_one
  intro t ht
  obtain ⟨h,h'⟩ := J t ht
  exact ⟨(M.regular Y t).flow h,h.good H,h'.showAt H T⟩

lemma arrive (H : Y.Good) (T : (Y.row off).Root) (J : feasible Y M a)
    (h : M.tap=none) : head (Y.row off) := by
  apply (thru H T J).first T (M.zero H T)
  change Y.x-(M.step Y 1).shift=0
  unfold step
  cases M.bend <;> simp [dist,h]

lemma headG (H : Y.Good) (T : (Y.row true).Root) (hk : Y.k≤Y.alpha) (h : gamma Y c) :
    head (Y.row true) := by
  obtain ⟨_,ha,hb⟩ := h
  exact arrive H T (gamma_safe H T hk ha hb) rfl

lemma headB (H : Y.Good) (T : (Y.row false).Root) (hs : Y.s=0)
    (hM : M=plain ∨ ∃ c,M=early c) (h : beta Y M) : head (Y.row false) := by
  obtain ⟨_,ha,hb⟩ := h
  have he : M.tap=none := by rcases hM with rfl|⟨_,rfl⟩ <;> rfl
  exact arrive H T (beta_safe H T hs hM ha hb) he

lemma headA (H : Y.Good) (T : (Y.row false).Root)
    (h₀ : M.bend=none) (ht : M.tap=none) (h : vary Y M) : head (Y.row false) := by
  obtain ⟨_,ha,hb⟩ := h
  exact arrive H T (vary_safe H T h₀ ha hb) ht
end Way

end PL01.Family.TwoQuery.Slate.Motion

import Papers.NettleInitial
import Papers.MyrtleFactsBeta
import Papers.HazelBPath
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

theorem beta_full {e : ℝ} (he : e∈Icc Gamma.mark Beta.mark) :
    (Beta.shape e).Full := by
  let Y := Beta.Runs.common Beta.path e
  have hd := Beta.domain he
  have hh := Beta.regular hd
  have H : Y.Good := hh.good (by linarith [hd.1])
  have T : (Y.row false).Root := (Beta.solve he).1
  have hz : Y.s=0 := hh.eq1
  have h (hr : head (Y.row false)) (hl : Slide.proofB Y) : (Y.row false).Full :=
    full T hr (Slide.beta_end H T hz hl)
  rcases Beta.routes hd with ⟨hr,hl⟩|⟨hr,hl⟩|⟨hr,hl⟩|⟨hr,hl⟩
  · exact h (Way.headB H T hz (.inr ⟨_,rfl⟩) (Way.getB3R hr)) (Slide.getB hl)
  · exact h (Way.headB H T hz (.inl rfl) (Way.getB4R hr)) (Slide.getB hl)
  · exact h (Way.headB H T hz (.inl rfl) (Way.getB5R hr)) (Slide.getB hl)
  exact h (Way.headA H T (M:=Way.plain) rfl rfl (Way.getB6R hr)) (Slide.getB hl)

end PL01.Family.TwoQuery.Slate.Motion

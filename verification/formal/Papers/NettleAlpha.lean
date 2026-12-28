import Papers.NettleShoulder
import Papers.MyrtleFactsAlpha
import Papers.HazelAPath
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

theorem alpha_full {e : ℝ} (he : e∈Icc Beta.mark (1:ℝ)) :
    (Alpha.shape e).Full := by
  let Y := Alpha.atE Alpha.path e
  have hd := Alpha.domain he
  have hh := Alpha.regular hd
  have H : Y.Good := hh.good (by linarith [hd.1]) (JoinOne.crosses.after hd he.1)
  have T : (Y.row false).Root := (Alpha.solve he).1
  have h (b : Bool) (hr : Way.vary Y (Way.direct b)) (hs : Way.vary Y (Way.shoulder b))
      (hl : Slide.proofA Y b) : (Y.row false).Full :=
    full T (Way.headA H T (M:=Way.direct b) rfl rfl hr) (Slide.alpha_end H T hs hl)
  rcases Alpha.routes hd with ⟨hr,hs,hl⟩|⟨hr,hs,hl⟩
  · exact h false (Way.getA6R hr) (Way.getA6S hs) (Slide.get6 hl)
  exact h true (Way.getA7R hr) (Way.getA7S hs) (Slide.get7 hl)

end PL01.Family.TwoQuery.Slate.Motion

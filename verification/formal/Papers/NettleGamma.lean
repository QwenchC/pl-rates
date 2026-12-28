import Papers.NettleInitial
import Papers.MyrtleFactsGamma
import Papers.HazelGPath
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

open Gamma
theorem gamma_full {e : ℝ} (he : e∈Icc Delta.mark Gamma.mark) :
    (Gamma.shape e).Full := by
  let Y := Gamma.Runs.common Gamma.path e
  have hd := Gamma.domain he
  have hh := Gamma.regular hd
  have H : Y.Good := hh.good (by linarith [hd.1]) (JoinThree.crosses.after hd he.1)
  have T : (Y.row true).Root := (Gamma.solve he).1
  have hz : Y.s=0 := hh.eq1
  have hn := Gamma.atMark.before hd he.2
  rw [Pi.neg_apply,neg_nonpos] at hn
  have hk : Y.k≤Y.alpha := (H.L_start hz).symm.trans_le
    (sub_nonneg.mp (show 0≤Y.alpha-Y.L from hn))
  have h (hp : ∃ c,Way.gamma Y c) (hl : Slide.proofG Y) : (Y.row true).Full := by
    obtain ⟨_,h₁⟩ := hp
    exact full T (Way.headG H T hk h₁) (Slide.gamma_end H T hk hl)
  rcases Gamma.routes hd with ⟨hr,hl⟩|⟨hr,hl⟩|⟨hr,hl⟩
  · exact h ⟨_,Way.getG1R (Y:=Y) hr⟩ (Slide.getG hl)
  · exact h ⟨_,Way.getG2R (Y:=Y) hr⟩ (Slide.getG hl)
  exact h ⟨_,Way.getG3R (Y:=Y) hr⟩ (Slide.getG hl)

end PL01.Family.TwoQuery.Slate.Motion

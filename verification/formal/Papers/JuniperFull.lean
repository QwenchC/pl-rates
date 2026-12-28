import Papers.JuniperArc
import Papers.JuniperLate
import Papers.FlaxHalf
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' η D : ℝ}

namespace Delta.Data.Ready
variable (H : Y.Ready)
include H

lemma interior (hd : d∈Icc (0:ℝ) Y.cc) :
    Planar.covered (Y.e^2) Y.row.R Y.z Y.row.terminalRadius (1+d) := by
  have h := H.1.toGood
  have hs : Y.stop=Y.cc-Y.S := rfl
  obtain ⟨hl,hu⟩ := hd
  rcases le_total d (Y.S-Y.stop) with he|he
  · have hm : Y.S-d∈Icc Y.stop Y.S := ⟨by linarith,by linarith⟩
    simpa using (h.latePlace hm).cover H (h.late_hold hm)
  have hm : (Y.cc-d)/2∈Icc (0:ℝ) Y.stop := ⟨by linarith,by linarith⟩
  have hh := (h.earlyPlace hm).cover H (h.early_hold H.2.1 hm)
  rwa [Data.touch,show Y.cc-2*((Y.cc-d)/2)=d by ring] at hh

theorem full : Y.row.Full := by
  have h := H.1.toGood
  have hc : 0≤Y.cc := by linarith [h.S,h.start_pos,show Y.stop=Y.cc-Y.S from rfl]
  have hi := left_mem_Icc.mpr h.start_pos.le
  obtain ⟨T,U,hb⟩ := (h.earlyPlace hi).get_base H (h.early_hold H.2.1 hi)
  apply (h.dock H).bridge H.1.root.last_range hb (I:=Icc (1:ℝ) (1+Y.cc)) isPreconnected_Icc
  · simp [hc]
  · simp [Data.touch,hc]
  intro u hu
  have hu' : u-1∈Icc (0:ℝ) Y.cc := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  simpa using H.interior hu'
end Delta.Data.Ready

namespace Delta
theorem full (hs : s∈Ioc (0:ℝ) mark) : (shape s).Full := by
  have hr : (atE path s).Ready :=
    ⟨solved hs,within hs,(spare.right s (domain (Ioc_subset_Icc_self hs)) hs.1).le⟩
  exact hr.full
end Delta

end PL01.Family.TwoQuery.Slate

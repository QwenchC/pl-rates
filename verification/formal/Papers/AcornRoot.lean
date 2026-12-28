import Papers.AcornVerify
import Papers.AcornTrial
import Papers.YarrowStability
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

theorem residual : (fun t => Upper.system.real Upper.cfg.n t (trial t))
    =O[𝓝 (0:ℝ)] (fun t => t^7) := by
  apply isBigO_pi.mpr
  intro i
  have he : proves advice argPack (Upper.system i.val) Pack.nil=true := by
    change Fin 6 at i
    fin_cases i
    · exact entry0
    · exact entry1
    · exact entry2
    · exact entry3
    · exact entry4
    · exact entry5
  have h := (proved (W:=fun t => args t (trial t)) trial_args he).2
  simp only [Pack.nil_ok,Seven.eval_scalar,sub_zero] at h
  exact h

theorem track : (fun t => Upper.path t-trial t) =O[𝓝 (0:ℝ)] (fun t => t^7) := by
  have h := Upper.regular (s:=0) ⟨by norm_num,by norm_num⟩
  obtain ⟨D,hD,hx,hf⟩ := h
  have he := (hD.transfer_bound hx.nh hf trial_cont.continuousAt junction).trans residual
  exact he.neg_left.congr (fun _ => neg_sub ..) (fun _ => rfl)

theorem actual (i : Fin Upper.cfg.n) : Along (fun t => Upper.path t i) (rows i.val).value :=
  (Along.poly _).transport (isBigO_pi.mp track i)

theorem actual_args (i : ℕ) : Along (fun t => args t (Upper.path t) i) (argPack i).value :=
  expand_args Upper.path actual i

end PL01.Family.TwoQuery.Slate.Expansion

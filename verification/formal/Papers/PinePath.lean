import Papers.PineCertificate
import Papers.HazelUPath
namespace PL01.Family.TwoQuery.Slate.Upper.Certified
open Plane
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
def HasRoutes (e : ℝ) (v : Point cfg) :=
  (Sound lawUR (args e v) ∧ Sound lawUL (args e v))
lemma cell000 : Sweep system tests HasRoutes patch000 patch000 := by
  apply Sweep.cell checked000
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked000 verifiedUR_U000 hs,
    apply_high (J:=lawUL) rfl rfl checked000 verifiedUL_U000 hs⟩
lemma cell001 : Sweep system tests HasRoutes patch001 patch001 := by
  apply Sweep.cell checked001
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked001 verifiedUR_U001 hs,
    apply_high (J:=lawUL) rfl rfl checked001 verifiedUL_U001 hs⟩
lemma cell002 : Sweep system tests HasRoutes patch002 patch002 := by
  apply Sweep.cell checked002
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked002 verifiedUR_U002 hs,
    apply_high (J:=lawUL) rfl rfl checked002 verifiedUL_U002 hs⟩
lemma cell003 : Sweep system tests HasRoutes patch003 patch003 := by
  apply Sweep.cell checked003
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked003 verifiedUR_U003 hs,
    apply_high (J:=lawUL) rfl rfl checked003 verifiedUL_U003 hs⟩
lemma cell004 : Sweep system tests HasRoutes patch004 patch004 := by
  apply Sweep.cell checked004
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked004 verifiedUR_U004 hs,
    apply_high (J:=lawUL) rfl rfl checked004 verifiedUL_U004 hs⟩
lemma cell005 : Sweep system tests HasRoutes patch005 patch005 := by
  apply Sweep.cell checked005
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked005 verifiedUR_U005 hs,
    apply_high (J:=lawUL) rfl rfl checked005 verifiedUL_U005 hs⟩
lemma cell006 : Sweep system tests HasRoutes patch006 patch006 := by
  apply Sweep.cell checked006
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked006 verifiedUR_U006 hs,
    apply_high (J:=lawUL) rfl rfl checked006 verifiedUL_U006 hs⟩
lemma cell007 : Sweep system tests HasRoutes patch007 patch007 := by
  apply Sweep.cell checked007
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked007 verifiedUR_U007 hs,
    apply_high (J:=lawUL) rfl rfl checked007 verifiedUL_U007 hs⟩
lemma cell008 : Sweep system tests HasRoutes patch008 patch008 := by
  apply Sweep.cell checked008
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked008 verifiedUR_U008 hs,
    apply_high (J:=lawUL) rfl rfl checked008 verifiedUL_U008 hs⟩
lemma cell009 : Sweep system tests HasRoutes patch009 patch009 := by
  apply Sweep.cell checked009
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked009 verifiedUR_U009 hs,
    apply_high (J:=lawUL) rfl rfl checked009 verifiedUL_U009 hs⟩
lemma cell010 : Sweep system tests HasRoutes patch010 patch010 := by
  apply Sweep.cell checked010
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked010 verifiedUR_U010 hs,
    apply_high (J:=lawUL) rfl rfl checked010 verifiedUL_U010 hs⟩
lemma cell011 : Sweep system tests HasRoutes patch011 patch011 := by
  apply Sweep.cell checked011
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked011 verifiedUR_U011 hs,
    apply_high (J:=lawUL) rfl rfl checked011 verifiedUL_U011 hs⟩
lemma cell012 : Sweep system tests HasRoutes patch012 patch012 := by
  apply Sweep.cell checked012
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked012 verifiedUR_U012 hs,
    apply_high (J:=lawUL) rfl rfl checked012 verifiedUL_U012 hs⟩
lemma cell013 : Sweep system tests HasRoutes patch013 patch013 := by
  apply Sweep.cell checked013
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked013 verifiedUR_U013 hs,
    apply_high (J:=lawUL) rfl rfl checked013 verifiedUL_U013 hs⟩
lemma cell014 : Sweep system tests HasRoutes patch014 patch014 := by
  apply Sweep.cell checked014
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked014 verifiedUR_U014 hs,
    apply_high (J:=lawUL) rfl rfl checked014 verifiedUL_U014 hs⟩
lemma cell015 : Sweep system tests HasRoutes patch015 patch015 := by
  apply Sweep.cell checked015
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked015 verifiedUR_U015 hs,
    apply_high (J:=lawUL) rfl rfl checked015 verifiedUL_U015 hs⟩
lemma cell016 : Sweep system tests HasRoutes patch016 patch016 := by
  apply Sweep.cell checked016
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked016 verifiedUR_U016 hs,
    apply_high (J:=lawUL) rfl rfl checked016 verifiedUL_U016 hs⟩
lemma cell017 : Sweep system tests HasRoutes patch017 patch017 := by
  apply Sweep.cell checked017
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked017 verifiedUR_U017 hs,
    apply_high (J:=lawUL) rfl rfl checked017 verifiedUL_U017 hs⟩
lemma cell018 : Sweep system tests HasRoutes patch018 patch018 := by
  apply Sweep.cell checked018
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked018 verifiedUR_U018 hs,
    apply_high (J:=lawUL) rfl rfl checked018 verifiedUL_U018 hs⟩
lemma cell019 : Sweep system tests HasRoutes patch019 patch019 := by
  apply Sweep.cell checked019
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked019 verifiedUR_U019 hs,
    apply_high (J:=lawUL) rfl rfl checked019 verifiedUL_U019 hs⟩
lemma cell020 : Sweep system tests HasRoutes patch020 patch020 := by
  apply Sweep.cell checked020
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked020 verifiedUR_U020 hs,
    apply_high (J:=lawUL) rfl rfl checked020 verifiedUL_U020 hs⟩
lemma cell021 : Sweep system tests HasRoutes patch021 patch021 := by
  apply Sweep.cell checked021
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked021 verifiedUR_U021 hs,
    apply_high (J:=lawUL) rfl rfl checked021 verifiedUL_U021 hs⟩
lemma cell022 : Sweep system tests HasRoutes patch022 patch022 := by
  apply Sweep.cell checked022
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked022 verifiedUR_U022 hs,
    apply_high (J:=lawUL) rfl rfl checked022 verifiedUL_U022 hs⟩
lemma cell023 : Sweep system tests HasRoutes patch023 patch023 := by
  apply Sweep.cell checked023
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked023 verifiedUR_U023 hs,
    apply_high (J:=lawUL) rfl rfl checked023 verifiedUL_U023 hs⟩
lemma cell024 : Sweep system tests HasRoutes patch024 patch024 := by
  apply Sweep.cell checked024
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked024 verifiedUR_U024 hs,
    apply_high (J:=lawUL) rfl rfl checked024 verifiedUL_U024 hs⟩
lemma cell025 : Sweep system tests HasRoutes patch025 patch025 := by
  apply Sweep.cell checked025
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked025 verifiedUR_U025 hs,
    apply_high (J:=lawUL) rfl rfl checked025 verifiedUL_U025 hs⟩
lemma cell026 : Sweep system tests HasRoutes patch026 patch026 := by
  apply Sweep.cell checked026
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked026 verifiedUR_U026 hs,
    apply_high (J:=lawUL) rfl rfl checked026 verifiedUL_U026 hs⟩
lemma cell027 : Sweep system tests HasRoutes patch027 patch027 := by
  apply Sweep.cell checked027
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked027 verifiedUR_U027 hs,
    apply_high (J:=lawUL) rfl rfl checked027 verifiedUL_U027 hs⟩
lemma cell028 : Sweep system tests HasRoutes patch028 patch028 := by
  apply Sweep.cell checked028
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked028 verifiedUR_U028 hs,
    apply_high (J:=lawUL) rfl rfl checked028 verifiedUL_U028 hs⟩
lemma cell029 : Sweep system tests HasRoutes patch029 patch029 := by
  apply Sweep.cell checked029
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked029 verifiedUR_U029 hs,
    apply_high (J:=lawUL) rfl rfl checked029 verifiedUL_U029 hs⟩
lemma cell030 : Sweep system tests HasRoutes patch030 patch030 := by
  apply Sweep.cell checked030
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked030 verifiedUR_U030 hs,
    apply_high (J:=lawUL) rfl rfl checked030 verifiedUL_U030 hs⟩
lemma cell031 : Sweep system tests HasRoutes patch031 patch031 := by
  apply Sweep.cell checked031
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked031 verifiedUR_U031 hs,
    apply_high (J:=lawUL) rfl rfl checked031 verifiedUL_U031 hs⟩
lemma cell032 : Sweep system tests HasRoutes patch032 patch032 := by
  apply Sweep.cell checked032
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked032 verifiedUR_U032 hs,
    apply_high (J:=lawUL) rfl rfl checked032 verifiedUL_U032 hs⟩
lemma cell033 : Sweep system tests HasRoutes patch033 patch033 := by
  apply Sweep.cell checked033
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked033 verifiedUR_U033 hs,
    apply_high (J:=lawUL) rfl rfl checked033 verifiedUL_U033 hs⟩
lemma cell034 : Sweep system tests HasRoutes patch034 patch034 := by
  apply Sweep.cell checked034
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked034 verifiedUR_U034 hs,
    apply_high (J:=lawUL) rfl rfl checked034 verifiedUL_U034 hs⟩
lemma cell035 : Sweep system tests HasRoutes patch035 patch035 := by
  apply Sweep.cell checked035
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked035 verifiedUR_U035 hs,
    apply_high (J:=lawUL) rfl rfl checked035 verifiedUL_U035 hs⟩
lemma cell036 : Sweep system tests HasRoutes patch036 patch036 := by
  apply Sweep.cell checked036
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked036 verifiedUR_U036 hs,
    apply_high (J:=lawUL) rfl rfl checked036 verifiedUL_U036 hs⟩
lemma cell037 : Sweep system tests HasRoutes patch037 patch037 := by
  apply Sweep.cell checked037
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked037 verifiedUR_U037 hs,
    apply_high (J:=lawUL) rfl rfl checked037 verifiedUL_U037 hs⟩
lemma cell038 : Sweep system tests HasRoutes patch038 patch038 := by
  apply Sweep.cell checked038
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked038 verifiedUR_U038 hs,
    apply_high (J:=lawUL) rfl rfl checked038 verifiedUL_U038 hs⟩
lemma cell039 : Sweep system tests HasRoutes patch039 patch039 := by
  apply Sweep.cell checked039
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked039 verifiedUR_U039 hs,
    apply_high (J:=lawUL) rfl rfl checked039 verifiedUL_U039 hs⟩
lemma cell040 : Sweep system tests HasRoutes patch040 patch040 := by
  apply Sweep.cell checked040
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked040 verifiedUR_U040 hs,
    apply_high (J:=lawUL) rfl rfl checked040 verifiedUL_U040 hs⟩
lemma cell041 : Sweep system tests HasRoutes patch041 patch041 := by
  apply Sweep.cell checked041
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked041 verifiedUR_U041 hs,
    apply_high (J:=lawUL) rfl rfl checked041 verifiedUL_U041 hs⟩
lemma cell042 : Sweep system tests HasRoutes patch042 patch042 := by
  apply Sweep.cell checked042
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked042 verifiedUR_U042 hs,
    apply_high (J:=lawUL) rfl rfl checked042 verifiedUL_U042 hs⟩
lemma cell043 : Sweep system tests HasRoutes patch043 patch043 := by
  apply Sweep.cell checked043
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked043 verifiedUR_U043 hs,
    apply_high (J:=lawUL) rfl rfl checked043 verifiedUL_U043 hs⟩
lemma cell044 : Sweep system tests HasRoutes patch044 patch044 := by
  apply Sweep.cell checked044
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked044 verifiedUR_U044 hs,
    apply_high (J:=lawUL) rfl rfl checked044 verifiedUL_U044 hs⟩
lemma cell045 : Sweep system tests HasRoutes patch045 patch045 := by
  apply Sweep.cell checked045
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked045 verifiedUR_U045 hs,
    apply_high (J:=lawUL) rfl rfl checked045 verifiedUL_U045 hs⟩
lemma cell046 : Sweep system tests HasRoutes patch046 patch046 := by
  apply Sweep.cell checked046
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked046 verifiedUR_U046 hs,
    apply_high (J:=lawUL) rfl rfl checked046 verifiedUL_U046 hs⟩
lemma cell047 : Sweep system tests HasRoutes patch047 patch047 := by
  apply Sweep.cell checked047
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked047 verifiedUR_U047 hs,
    apply_high (J:=lawUL) rfl rfl checked047 verifiedUL_U047 hs⟩
lemma cell048 : Sweep system tests HasRoutes patch048 patch048 := by
  apply Sweep.cell checked048
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked048 verifiedUR_U048 hs,
    apply_high (J:=lawUL) rfl rfl checked048 verifiedUL_U048 hs⟩
lemma cell049 : Sweep system tests HasRoutes patch049 patch049 := by
  apply Sweep.cell checked049
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked049 verifiedUR_U049 hs,
    apply_high (J:=lawUL) rfl rfl checked049 verifiedUL_U049 hs⟩
lemma cell050 : Sweep system tests HasRoutes patch050 patch050 := by
  apply Sweep.cell checked050
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked050 verifiedUR_U050 hs,
    apply_high (J:=lawUL) rfl rfl checked050 verifiedUL_U050 hs⟩
lemma cell051 : Sweep system tests HasRoutes patch051 patch051 := by
  apply Sweep.cell checked051
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked051 verifiedUR_U051 hs,
    apply_high (J:=lawUL) rfl rfl checked051 verifiedUL_U051 hs⟩
lemma cell052 : Sweep system tests HasRoutes patch052 patch052 := by
  apply Sweep.cell checked052
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked052 verifiedUR_U052 hs,
    apply_high (J:=lawUL) rfl rfl checked052 verifiedUL_U052 hs⟩
lemma cell053 : Sweep system tests HasRoutes patch053 patch053 := by
  apply Sweep.cell checked053
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked053 verifiedUR_U053 hs,
    apply_high (J:=lawUL) rfl rfl checked053 verifiedUL_U053 hs⟩
lemma cell054 : Sweep system tests HasRoutes patch054 patch054 := by
  apply Sweep.cell checked054
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked054 verifiedUR_U054 hs,
    apply_high (J:=lawUL) rfl rfl checked054 verifiedUL_U054 hs⟩
lemma cell055 : Sweep system tests HasRoutes patch055 patch055 := by
  apply Sweep.cell checked055
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked055 verifiedUR_U055 hs,
    apply_high (J:=lawUL) rfl rfl checked055 verifiedUL_U055 hs⟩
lemma cell056 : Sweep system tests HasRoutes patch056 patch056 := by
  apply Sweep.cell checked056
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked056 verifiedUR_U056 hs,
    apply_high (J:=lawUL) rfl rfl checked056 verifiedUL_U056 hs⟩
lemma cell057 : Sweep system tests HasRoutes patch057 patch057 := by
  apply Sweep.cell checked057
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked057 verifiedUR_U057 hs,
    apply_high (J:=lawUL) rfl rfl checked057 verifiedUL_U057 hs⟩
lemma cell058 : Sweep system tests HasRoutes patch058 patch058 := by
  apply Sweep.cell checked058
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked058 verifiedUR_U058 hs,
    apply_high (J:=lawUL) rfl rfl checked058 verifiedUL_U058 hs⟩
lemma cell059 : Sweep system tests HasRoutes patch059 patch059 := by
  apply Sweep.cell checked059
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked059 verifiedUR_U059 hs,
    apply_high (J:=lawUL) rfl rfl checked059 verifiedUL_U059 hs⟩
lemma cell060 : Sweep system tests HasRoutes patch060 patch060 := by
  apply Sweep.cell checked060
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked060 verifiedUR_U060 hs,
    apply_high (J:=lawUL) rfl rfl checked060 verifiedUL_U060 hs⟩
lemma cell061 : Sweep system tests HasRoutes patch061 patch061 := by
  apply Sweep.cell checked061
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked061 verifiedUR_U061 hs,
    apply_high (J:=lawUL) rfl rfl checked061 verifiedUL_U061 hs⟩
lemma cell062 : Sweep system tests HasRoutes patch062 patch062 := by
  apply Sweep.cell checked062
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked062 verifiedUR_U062 hs,
    apply_high (J:=lawUL) rfl rfl checked062 verifiedUL_U062 hs⟩
lemma cell063 : Sweep system tests HasRoutes patch063 patch063 := by
  apply Sweep.cell checked063
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked063 verifiedUR_U063 hs,
    apply_high (J:=lawUL) rfl rfl checked063 verifiedUL_U063 hs⟩
lemma cell064 : Sweep system tests HasRoutes patch064 patch064 := by
  apply Sweep.cell checked064
  intro s hs
  exact ⟨apply_high (J:=lawUR) rfl rfl checked064 verifiedUR_U064 hs,
    apply_high (J:=lawUL) rfl rfl checked064 verifiedUL_U064 hs⟩
lemma flow000_001 : Sweep system tests HasRoutes patch000 patch001 :=
  Sweep.join cell000 cell001 (by unfold Patch.touches;decide +kernel) edge000
lemma flow000_002 : Sweep system tests HasRoutes patch000 patch002 :=
  Sweep.join flow000_001 cell002 (by unfold Patch.touches;decide +kernel) edge001
lemma flow003_004 : Sweep system tests HasRoutes patch003 patch004 :=
  Sweep.join cell003 cell004 (by unfold Patch.touches;decide +kernel) edge003
lemma flow000_004 : Sweep system tests HasRoutes patch000 patch004 :=
  Sweep.join flow000_002 flow003_004 (by unfold Patch.touches;decide +kernel) edge002
lemma flow005_006 : Sweep system tests HasRoutes patch005 patch006 :=
  Sweep.join cell005 cell006 (by unfold Patch.touches;decide +kernel) edge005
lemma flow007_008 : Sweep system tests HasRoutes patch007 patch008 :=
  Sweep.join cell007 cell008 (by unfold Patch.touches;decide +kernel) edge007
lemma flow005_008 : Sweep system tests HasRoutes patch005 patch008 :=
  Sweep.join flow005_006 flow007_008 (by unfold Patch.touches;decide +kernel) edge006
lemma flow000_008 : Sweep system tests HasRoutes patch000 patch008 :=
  Sweep.join flow000_004 flow005_008 (by unfold Patch.touches;decide +kernel) edge004
lemma flow009_010 : Sweep system tests HasRoutes patch009 patch010 :=
  Sweep.join cell009 cell010 (by unfold Patch.touches;decide +kernel) edge009
lemma flow011_012 : Sweep system tests HasRoutes patch011 patch012 :=
  Sweep.join cell011 cell012 (by unfold Patch.touches;decide +kernel) edge011
lemma flow009_012 : Sweep system tests HasRoutes patch009 patch012 :=
  Sweep.join flow009_010 flow011_012 (by unfold Patch.touches;decide +kernel) edge010
lemma flow013_014 : Sweep system tests HasRoutes patch013 patch014 :=
  Sweep.join cell013 cell014 (by unfold Patch.touches;decide +kernel) edge013
lemma flow015_016 : Sweep system tests HasRoutes patch015 patch016 :=
  Sweep.join cell015 cell016 (by unfold Patch.touches;decide +kernel) edge015
lemma flow013_016 : Sweep system tests HasRoutes patch013 patch016 :=
  Sweep.join flow013_014 flow015_016 (by unfold Patch.touches;decide +kernel) edge014
lemma flow009_016 : Sweep system tests HasRoutes patch009 patch016 :=
  Sweep.join flow009_012 flow013_016 (by unfold Patch.touches;decide +kernel) edge012
lemma flow000_016 : Sweep system tests HasRoutes patch000 patch016 :=
  Sweep.join flow000_008 flow009_016 (by unfold Patch.touches;decide +kernel) edge008
lemma flow017_018 : Sweep system tests HasRoutes patch017 patch018 :=
  Sweep.join cell017 cell018 (by unfold Patch.touches;decide +kernel) edge017
lemma flow019_020 : Sweep system tests HasRoutes patch019 patch020 :=
  Sweep.join cell019 cell020 (by unfold Patch.touches;decide +kernel) edge019
lemma flow017_020 : Sweep system tests HasRoutes patch017 patch020 :=
  Sweep.join flow017_018 flow019_020 (by unfold Patch.touches;decide +kernel) edge018
lemma flow021_022 : Sweep system tests HasRoutes patch021 patch022 :=
  Sweep.join cell021 cell022 (by unfold Patch.touches;decide +kernel) edge021
lemma flow023_024 : Sweep system tests HasRoutes patch023 patch024 :=
  Sweep.join cell023 cell024 (by unfold Patch.touches;decide +kernel) edge023
lemma flow021_024 : Sweep system tests HasRoutes patch021 patch024 :=
  Sweep.join flow021_022 flow023_024 (by unfold Patch.touches;decide +kernel) edge022
lemma flow017_024 : Sweep system tests HasRoutes patch017 patch024 :=
  Sweep.join flow017_020 flow021_024 (by unfold Patch.touches;decide +kernel) edge020
lemma flow025_026 : Sweep system tests HasRoutes patch025 patch026 :=
  Sweep.join cell025 cell026 (by unfold Patch.touches;decide +kernel) edge025
lemma flow027_028 : Sweep system tests HasRoutes patch027 patch028 :=
  Sweep.join cell027 cell028 (by unfold Patch.touches;decide +kernel) edge027
lemma flow025_028 : Sweep system tests HasRoutes patch025 patch028 :=
  Sweep.join flow025_026 flow027_028 (by unfold Patch.touches;decide +kernel) edge026
lemma flow029_030 : Sweep system tests HasRoutes patch029 patch030 :=
  Sweep.join cell029 cell030 (by unfold Patch.touches;decide +kernel) edge029
lemma flow031_032 : Sweep system tests HasRoutes patch031 patch032 :=
  Sweep.join cell031 cell032 (by unfold Patch.touches;decide +kernel) edge031
lemma flow029_032 : Sweep system tests HasRoutes patch029 patch032 :=
  Sweep.join flow029_030 flow031_032 (by unfold Patch.touches;decide +kernel) edge030
lemma flow025_032 : Sweep system tests HasRoutes patch025 patch032 :=
  Sweep.join flow025_028 flow029_032 (by unfold Patch.touches;decide +kernel) edge028
lemma flow017_032 : Sweep system tests HasRoutes patch017 patch032 :=
  Sweep.join flow017_024 flow025_032 (by unfold Patch.touches;decide +kernel) edge024
lemma flow000_032 : Sweep system tests HasRoutes patch000 patch032 :=
  Sweep.join flow000_016 flow017_032 (by unfold Patch.touches;decide +kernel) edge016
lemma flow033_034 : Sweep system tests HasRoutes patch033 patch034 :=
  Sweep.join cell033 cell034 (by unfold Patch.touches;decide +kernel) edge033
lemma flow035_036 : Sweep system tests HasRoutes patch035 patch036 :=
  Sweep.join cell035 cell036 (by unfold Patch.touches;decide +kernel) edge035
lemma flow033_036 : Sweep system tests HasRoutes patch033 patch036 :=
  Sweep.join flow033_034 flow035_036 (by unfold Patch.touches;decide +kernel) edge034
lemma flow037_038 : Sweep system tests HasRoutes patch037 patch038 :=
  Sweep.join cell037 cell038 (by unfold Patch.touches;decide +kernel) edge037
lemma flow039_040 : Sweep system tests HasRoutes patch039 patch040 :=
  Sweep.join cell039 cell040 (by unfold Patch.touches;decide +kernel) edge039
lemma flow037_040 : Sweep system tests HasRoutes patch037 patch040 :=
  Sweep.join flow037_038 flow039_040 (by unfold Patch.touches;decide +kernel) edge038
lemma flow033_040 : Sweep system tests HasRoutes patch033 patch040 :=
  Sweep.join flow033_036 flow037_040 (by unfold Patch.touches;decide +kernel) edge036
lemma flow041_042 : Sweep system tests HasRoutes patch041 patch042 :=
  Sweep.join cell041 cell042 (by unfold Patch.touches;decide +kernel) edge041
lemma flow043_044 : Sweep system tests HasRoutes patch043 patch044 :=
  Sweep.join cell043 cell044 (by unfold Patch.touches;decide +kernel) edge043
lemma flow041_044 : Sweep system tests HasRoutes patch041 patch044 :=
  Sweep.join flow041_042 flow043_044 (by unfold Patch.touches;decide +kernel) edge042
lemma flow045_046 : Sweep system tests HasRoutes patch045 patch046 :=
  Sweep.join cell045 cell046 (by unfold Patch.touches;decide +kernel) edge045
lemma flow047_048 : Sweep system tests HasRoutes patch047 patch048 :=
  Sweep.join cell047 cell048 (by unfold Patch.touches;decide +kernel) edge047
lemma flow045_048 : Sweep system tests HasRoutes patch045 patch048 :=
  Sweep.join flow045_046 flow047_048 (by unfold Patch.touches;decide +kernel) edge046
lemma flow041_048 : Sweep system tests HasRoutes patch041 patch048 :=
  Sweep.join flow041_044 flow045_048 (by unfold Patch.touches;decide +kernel) edge044
lemma flow033_048 : Sweep system tests HasRoutes patch033 patch048 :=
  Sweep.join flow033_040 flow041_048 (by unfold Patch.touches;decide +kernel) edge040
lemma flow049_050 : Sweep system tests HasRoutes patch049 patch050 :=
  Sweep.join cell049 cell050 (by unfold Patch.touches;decide +kernel) edge049
lemma flow051_052 : Sweep system tests HasRoutes patch051 patch052 :=
  Sweep.join cell051 cell052 (by unfold Patch.touches;decide +kernel) edge051
lemma flow049_052 : Sweep system tests HasRoutes patch049 patch052 :=
  Sweep.join flow049_050 flow051_052 (by unfold Patch.touches;decide +kernel) edge050
lemma flow053_054 : Sweep system tests HasRoutes patch053 patch054 :=
  Sweep.join cell053 cell054 (by unfold Patch.touches;decide +kernel) edge053
lemma flow055_056 : Sweep system tests HasRoutes patch055 patch056 :=
  Sweep.join cell055 cell056 (by unfold Patch.touches;decide +kernel) edge055
lemma flow053_056 : Sweep system tests HasRoutes patch053 patch056 :=
  Sweep.join flow053_054 flow055_056 (by unfold Patch.touches;decide +kernel) edge054
lemma flow049_056 : Sweep system tests HasRoutes patch049 patch056 :=
  Sweep.join flow049_052 flow053_056 (by unfold Patch.touches;decide +kernel) edge052
lemma flow057_058 : Sweep system tests HasRoutes patch057 patch058 :=
  Sweep.join cell057 cell058 (by unfold Patch.touches;decide +kernel) edge057
lemma flow059_060 : Sweep system tests HasRoutes patch059 patch060 :=
  Sweep.join cell059 cell060 (by unfold Patch.touches;decide +kernel) edge059
lemma flow057_060 : Sweep system tests HasRoutes patch057 patch060 :=
  Sweep.join flow057_058 flow059_060 (by unfold Patch.touches;decide +kernel) edge058
lemma flow061_062 : Sweep system tests HasRoutes patch061 patch062 :=
  Sweep.join cell061 cell062 (by unfold Patch.touches;decide +kernel) edge061
lemma flow063_064 : Sweep system tests HasRoutes patch063 patch064 :=
  Sweep.join cell063 cell064 (by unfold Patch.touches;decide +kernel) edge063
lemma flow061_064 : Sweep system tests HasRoutes patch061 patch064 :=
  Sweep.join flow061_062 flow063_064 (by unfold Patch.touches;decide +kernel) edge062
lemma flow057_064 : Sweep system tests HasRoutes patch057 patch064 :=
  Sweep.join flow057_060 flow061_064 (by unfold Patch.touches;decide +kernel) edge060
lemma flow049_064 : Sweep system tests HasRoutes patch049 patch064 :=
  Sweep.join flow049_056 flow057_064 (by unfold Patch.touches;decide +kernel) edge056
lemma flow033_064 : Sweep system tests HasRoutes patch033 patch064 :=
  Sweep.join flow033_048 flow049_064 (by unfold Patch.touches;decide +kernel) edge048
lemma flow000_064 : Sweep system tests HasRoutes patch000 patch064 :=
  Sweep.join flow000_032 flow033_064 (by unfold Patch.touches;decide +kernel) edge032
theorem routes {s : ℝ} (hs : s∈Set.Icc (-1/256:ℝ) (129/256)) : HasRoutes s (path s) := by
  rw [← first,← last] at hs
  exact flow000_064.transfer part000_064 hs
end PL01.Family.TwoQuery.Slate.Upper.Certified

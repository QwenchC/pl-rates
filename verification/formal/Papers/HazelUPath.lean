import Papers.HazelSweep
import Papers.CedarUPath
import Papers.HazelU000
import Papers.HazelU001
import Papers.HazelU002
import Papers.HazelU003
import Papers.HazelU004
import Papers.HazelU005
import Papers.HazelU006
import Papers.HazelU007
import Papers.HazelU008
import Papers.HazelU009
import Papers.HazelU010
import Papers.HazelU011
import Papers.HazelU012
import Papers.HazelU013
import Papers.HazelU014
import Papers.HazelU015
import Papers.HazelU016
import Papers.HazelU017
import Papers.HazelU018
import Papers.HazelU019
import Papers.HazelU020
import Papers.HazelU021
import Papers.HazelU022
import Papers.HazelU023
import Papers.HazelU024
import Papers.HazelU025
import Papers.HazelU026
import Papers.HazelU027
import Papers.HazelU028
import Papers.HazelU029
import Papers.HazelU030
import Papers.HazelU031
import Papers.HazelU032
import Papers.HazelU033
import Papers.HazelU034
import Papers.HazelU035
import Papers.HazelU036
import Papers.HazelU037
import Papers.HazelU038
import Papers.HazelU039
import Papers.HazelU040
import Papers.HazelU041
import Papers.HazelU042
import Papers.HazelU043
import Papers.HazelU044
import Papers.HazelU045
import Papers.HazelU046
import Papers.HazelU047
import Papers.HazelU048
import Papers.HazelU049
import Papers.HazelU050
import Papers.HazelU051
import Papers.HazelU052
import Papers.HazelU053
import Papers.HazelU054
import Papers.HazelU055
import Papers.HazelU056
import Papers.HazelU057
import Papers.HazelU058
import Papers.HazelU059
import Papers.HazelU060
import Papers.HazelU061
import Papers.HazelU062
import Papers.HazelU063
import Papers.HazelU064
namespace PL01.Family.TwoQuery.Slate.Upper
open Plane
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
def HasRoutes (e : ℝ) (v : Point cfg) :=
  (lawUR.okay (args e v) ∧ lawUL.okay (args e v))
lemma cell000 : Sweep system tests HasRoutes patch000 patch000 := by
  apply Sweep.cell checked000
  intro s hs
  exact ⟨resolve checked000 verifiedUR_U000 s hs,
    resolve checked000 verifiedUL_U000 s hs⟩
lemma cell001 : Sweep system tests HasRoutes patch001 patch001 := by
  apply Sweep.cell checked001
  intro s hs
  exact ⟨resolve checked001 verifiedUR_U001 s hs,
    resolve checked001 verifiedUL_U001 s hs⟩
lemma cell002 : Sweep system tests HasRoutes patch002 patch002 := by
  apply Sweep.cell checked002
  intro s hs
  exact ⟨resolve checked002 verifiedUR_U002 s hs,
    resolve checked002 verifiedUL_U002 s hs⟩
lemma cell003 : Sweep system tests HasRoutes patch003 patch003 := by
  apply Sweep.cell checked003
  intro s hs
  exact ⟨resolve checked003 verifiedUR_U003 s hs,
    resolve checked003 verifiedUL_U003 s hs⟩
lemma cell004 : Sweep system tests HasRoutes patch004 patch004 := by
  apply Sweep.cell checked004
  intro s hs
  exact ⟨resolve checked004 verifiedUR_U004 s hs,
    resolve checked004 verifiedUL_U004 s hs⟩
lemma cell005 : Sweep system tests HasRoutes patch005 patch005 := by
  apply Sweep.cell checked005
  intro s hs
  exact ⟨resolve checked005 verifiedUR_U005 s hs,
    resolve checked005 verifiedUL_U005 s hs⟩
lemma cell006 : Sweep system tests HasRoutes patch006 patch006 := by
  apply Sweep.cell checked006
  intro s hs
  exact ⟨resolve checked006 verifiedUR_U006 s hs,
    resolve checked006 verifiedUL_U006 s hs⟩
lemma cell007 : Sweep system tests HasRoutes patch007 patch007 := by
  apply Sweep.cell checked007
  intro s hs
  exact ⟨resolve checked007 verifiedUR_U007 s hs,
    resolve checked007 verifiedUL_U007 s hs⟩
lemma cell008 : Sweep system tests HasRoutes patch008 patch008 := by
  apply Sweep.cell checked008
  intro s hs
  exact ⟨resolve checked008 verifiedUR_U008 s hs,
    resolve checked008 verifiedUL_U008 s hs⟩
lemma cell009 : Sweep system tests HasRoutes patch009 patch009 := by
  apply Sweep.cell checked009
  intro s hs
  exact ⟨resolve checked009 verifiedUR_U009 s hs,
    resolve checked009 verifiedUL_U009 s hs⟩
lemma cell010 : Sweep system tests HasRoutes patch010 patch010 := by
  apply Sweep.cell checked010
  intro s hs
  exact ⟨resolve checked010 verifiedUR_U010 s hs,
    resolve checked010 verifiedUL_U010 s hs⟩
lemma cell011 : Sweep system tests HasRoutes patch011 patch011 := by
  apply Sweep.cell checked011
  intro s hs
  exact ⟨resolve checked011 verifiedUR_U011 s hs,
    resolve checked011 verifiedUL_U011 s hs⟩
lemma cell012 : Sweep system tests HasRoutes patch012 patch012 := by
  apply Sweep.cell checked012
  intro s hs
  exact ⟨resolve checked012 verifiedUR_U012 s hs,
    resolve checked012 verifiedUL_U012 s hs⟩
lemma cell013 : Sweep system tests HasRoutes patch013 patch013 := by
  apply Sweep.cell checked013
  intro s hs
  exact ⟨resolve checked013 verifiedUR_U013 s hs,
    resolve checked013 verifiedUL_U013 s hs⟩
lemma cell014 : Sweep system tests HasRoutes patch014 patch014 := by
  apply Sweep.cell checked014
  intro s hs
  exact ⟨resolve checked014 verifiedUR_U014 s hs,
    resolve checked014 verifiedUL_U014 s hs⟩
lemma cell015 : Sweep system tests HasRoutes patch015 patch015 := by
  apply Sweep.cell checked015
  intro s hs
  exact ⟨resolve checked015 verifiedUR_U015 s hs,
    resolve checked015 verifiedUL_U015 s hs⟩
lemma cell016 : Sweep system tests HasRoutes patch016 patch016 := by
  apply Sweep.cell checked016
  intro s hs
  exact ⟨resolve checked016 verifiedUR_U016 s hs,
    resolve checked016 verifiedUL_U016 s hs⟩
lemma cell017 : Sweep system tests HasRoutes patch017 patch017 := by
  apply Sweep.cell checked017
  intro s hs
  exact ⟨resolve checked017 verifiedUR_U017 s hs,
    resolve checked017 verifiedUL_U017 s hs⟩
lemma cell018 : Sweep system tests HasRoutes patch018 patch018 := by
  apply Sweep.cell checked018
  intro s hs
  exact ⟨resolve checked018 verifiedUR_U018 s hs,
    resolve checked018 verifiedUL_U018 s hs⟩
lemma cell019 : Sweep system tests HasRoutes patch019 patch019 := by
  apply Sweep.cell checked019
  intro s hs
  exact ⟨resolve checked019 verifiedUR_U019 s hs,
    resolve checked019 verifiedUL_U019 s hs⟩
lemma cell020 : Sweep system tests HasRoutes patch020 patch020 := by
  apply Sweep.cell checked020
  intro s hs
  exact ⟨resolve checked020 verifiedUR_U020 s hs,
    resolve checked020 verifiedUL_U020 s hs⟩
lemma cell021 : Sweep system tests HasRoutes patch021 patch021 := by
  apply Sweep.cell checked021
  intro s hs
  exact ⟨resolve checked021 verifiedUR_U021 s hs,
    resolve checked021 verifiedUL_U021 s hs⟩
lemma cell022 : Sweep system tests HasRoutes patch022 patch022 := by
  apply Sweep.cell checked022
  intro s hs
  exact ⟨resolve checked022 verifiedUR_U022 s hs,
    resolve checked022 verifiedUL_U022 s hs⟩
lemma cell023 : Sweep system tests HasRoutes patch023 patch023 := by
  apply Sweep.cell checked023
  intro s hs
  exact ⟨resolve checked023 verifiedUR_U023 s hs,
    resolve checked023 verifiedUL_U023 s hs⟩
lemma cell024 : Sweep system tests HasRoutes patch024 patch024 := by
  apply Sweep.cell checked024
  intro s hs
  exact ⟨resolve checked024 verifiedUR_U024 s hs,
    resolve checked024 verifiedUL_U024 s hs⟩
lemma cell025 : Sweep system tests HasRoutes patch025 patch025 := by
  apply Sweep.cell checked025
  intro s hs
  exact ⟨resolve checked025 verifiedUR_U025 s hs,
    resolve checked025 verifiedUL_U025 s hs⟩
lemma cell026 : Sweep system tests HasRoutes patch026 patch026 := by
  apply Sweep.cell checked026
  intro s hs
  exact ⟨resolve checked026 verifiedUR_U026 s hs,
    resolve checked026 verifiedUL_U026 s hs⟩
lemma cell027 : Sweep system tests HasRoutes patch027 patch027 := by
  apply Sweep.cell checked027
  intro s hs
  exact ⟨resolve checked027 verifiedUR_U027 s hs,
    resolve checked027 verifiedUL_U027 s hs⟩
lemma cell028 : Sweep system tests HasRoutes patch028 patch028 := by
  apply Sweep.cell checked028
  intro s hs
  exact ⟨resolve checked028 verifiedUR_U028 s hs,
    resolve checked028 verifiedUL_U028 s hs⟩
lemma cell029 : Sweep system tests HasRoutes patch029 patch029 := by
  apply Sweep.cell checked029
  intro s hs
  exact ⟨resolve checked029 verifiedUR_U029 s hs,
    resolve checked029 verifiedUL_U029 s hs⟩
lemma cell030 : Sweep system tests HasRoutes patch030 patch030 := by
  apply Sweep.cell checked030
  intro s hs
  exact ⟨resolve checked030 verifiedUR_U030 s hs,
    resolve checked030 verifiedUL_U030 s hs⟩
lemma cell031 : Sweep system tests HasRoutes patch031 patch031 := by
  apply Sweep.cell checked031
  intro s hs
  exact ⟨resolve checked031 verifiedUR_U031 s hs,
    resolve checked031 verifiedUL_U031 s hs⟩
lemma cell032 : Sweep system tests HasRoutes patch032 patch032 := by
  apply Sweep.cell checked032
  intro s hs
  exact ⟨resolve checked032 verifiedUR_U032 s hs,
    resolve checked032 verifiedUL_U032 s hs⟩
lemma cell033 : Sweep system tests HasRoutes patch033 patch033 := by
  apply Sweep.cell checked033
  intro s hs
  exact ⟨resolve checked033 verifiedUR_U033 s hs,
    resolve checked033 verifiedUL_U033 s hs⟩
lemma cell034 : Sweep system tests HasRoutes patch034 patch034 := by
  apply Sweep.cell checked034
  intro s hs
  exact ⟨resolve checked034 verifiedUR_U034 s hs,
    resolve checked034 verifiedUL_U034 s hs⟩
lemma cell035 : Sweep system tests HasRoutes patch035 patch035 := by
  apply Sweep.cell checked035
  intro s hs
  exact ⟨resolve checked035 verifiedUR_U035 s hs,
    resolve checked035 verifiedUL_U035 s hs⟩
lemma cell036 : Sweep system tests HasRoutes patch036 patch036 := by
  apply Sweep.cell checked036
  intro s hs
  exact ⟨resolve checked036 verifiedUR_U036 s hs,
    resolve checked036 verifiedUL_U036 s hs⟩
lemma cell037 : Sweep system tests HasRoutes patch037 patch037 := by
  apply Sweep.cell checked037
  intro s hs
  exact ⟨resolve checked037 verifiedUR_U037 s hs,
    resolve checked037 verifiedUL_U037 s hs⟩
lemma cell038 : Sweep system tests HasRoutes patch038 patch038 := by
  apply Sweep.cell checked038
  intro s hs
  exact ⟨resolve checked038 verifiedUR_U038 s hs,
    resolve checked038 verifiedUL_U038 s hs⟩
lemma cell039 : Sweep system tests HasRoutes patch039 patch039 := by
  apply Sweep.cell checked039
  intro s hs
  exact ⟨resolve checked039 verifiedUR_U039 s hs,
    resolve checked039 verifiedUL_U039 s hs⟩
lemma cell040 : Sweep system tests HasRoutes patch040 patch040 := by
  apply Sweep.cell checked040
  intro s hs
  exact ⟨resolve checked040 verifiedUR_U040 s hs,
    resolve checked040 verifiedUL_U040 s hs⟩
lemma cell041 : Sweep system tests HasRoutes patch041 patch041 := by
  apply Sweep.cell checked041
  intro s hs
  exact ⟨resolve checked041 verifiedUR_U041 s hs,
    resolve checked041 verifiedUL_U041 s hs⟩
lemma cell042 : Sweep system tests HasRoutes patch042 patch042 := by
  apply Sweep.cell checked042
  intro s hs
  exact ⟨resolve checked042 verifiedUR_U042 s hs,
    resolve checked042 verifiedUL_U042 s hs⟩
lemma cell043 : Sweep system tests HasRoutes patch043 patch043 := by
  apply Sweep.cell checked043
  intro s hs
  exact ⟨resolve checked043 verifiedUR_U043 s hs,
    resolve checked043 verifiedUL_U043 s hs⟩
lemma cell044 : Sweep system tests HasRoutes patch044 patch044 := by
  apply Sweep.cell checked044
  intro s hs
  exact ⟨resolve checked044 verifiedUR_U044 s hs,
    resolve checked044 verifiedUL_U044 s hs⟩
lemma cell045 : Sweep system tests HasRoutes patch045 patch045 := by
  apply Sweep.cell checked045
  intro s hs
  exact ⟨resolve checked045 verifiedUR_U045 s hs,
    resolve checked045 verifiedUL_U045 s hs⟩
lemma cell046 : Sweep system tests HasRoutes patch046 patch046 := by
  apply Sweep.cell checked046
  intro s hs
  exact ⟨resolve checked046 verifiedUR_U046 s hs,
    resolve checked046 verifiedUL_U046 s hs⟩
lemma cell047 : Sweep system tests HasRoutes patch047 patch047 := by
  apply Sweep.cell checked047
  intro s hs
  exact ⟨resolve checked047 verifiedUR_U047 s hs,
    resolve checked047 verifiedUL_U047 s hs⟩
lemma cell048 : Sweep system tests HasRoutes patch048 patch048 := by
  apply Sweep.cell checked048
  intro s hs
  exact ⟨resolve checked048 verifiedUR_U048 s hs,
    resolve checked048 verifiedUL_U048 s hs⟩
lemma cell049 : Sweep system tests HasRoutes patch049 patch049 := by
  apply Sweep.cell checked049
  intro s hs
  exact ⟨resolve checked049 verifiedUR_U049 s hs,
    resolve checked049 verifiedUL_U049 s hs⟩
lemma cell050 : Sweep system tests HasRoutes patch050 patch050 := by
  apply Sweep.cell checked050
  intro s hs
  exact ⟨resolve checked050 verifiedUR_U050 s hs,
    resolve checked050 verifiedUL_U050 s hs⟩
lemma cell051 : Sweep system tests HasRoutes patch051 patch051 := by
  apply Sweep.cell checked051
  intro s hs
  exact ⟨resolve checked051 verifiedUR_U051 s hs,
    resolve checked051 verifiedUL_U051 s hs⟩
lemma cell052 : Sweep system tests HasRoutes patch052 patch052 := by
  apply Sweep.cell checked052
  intro s hs
  exact ⟨resolve checked052 verifiedUR_U052 s hs,
    resolve checked052 verifiedUL_U052 s hs⟩
lemma cell053 : Sweep system tests HasRoutes patch053 patch053 := by
  apply Sweep.cell checked053
  intro s hs
  exact ⟨resolve checked053 verifiedUR_U053 s hs,
    resolve checked053 verifiedUL_U053 s hs⟩
lemma cell054 : Sweep system tests HasRoutes patch054 patch054 := by
  apply Sweep.cell checked054
  intro s hs
  exact ⟨resolve checked054 verifiedUR_U054 s hs,
    resolve checked054 verifiedUL_U054 s hs⟩
lemma cell055 : Sweep system tests HasRoutes patch055 patch055 := by
  apply Sweep.cell checked055
  intro s hs
  exact ⟨resolve checked055 verifiedUR_U055 s hs,
    resolve checked055 verifiedUL_U055 s hs⟩
lemma cell056 : Sweep system tests HasRoutes patch056 patch056 := by
  apply Sweep.cell checked056
  intro s hs
  exact ⟨resolve checked056 verifiedUR_U056 s hs,
    resolve checked056 verifiedUL_U056 s hs⟩
lemma cell057 : Sweep system tests HasRoutes patch057 patch057 := by
  apply Sweep.cell checked057
  intro s hs
  exact ⟨resolve checked057 verifiedUR_U057 s hs,
    resolve checked057 verifiedUL_U057 s hs⟩
lemma cell058 : Sweep system tests HasRoutes patch058 patch058 := by
  apply Sweep.cell checked058
  intro s hs
  exact ⟨resolve checked058 verifiedUR_U058 s hs,
    resolve checked058 verifiedUL_U058 s hs⟩
lemma cell059 : Sweep system tests HasRoutes patch059 patch059 := by
  apply Sweep.cell checked059
  intro s hs
  exact ⟨resolve checked059 verifiedUR_U059 s hs,
    resolve checked059 verifiedUL_U059 s hs⟩
lemma cell060 : Sweep system tests HasRoutes patch060 patch060 := by
  apply Sweep.cell checked060
  intro s hs
  exact ⟨resolve checked060 verifiedUR_U060 s hs,
    resolve checked060 verifiedUL_U060 s hs⟩
lemma cell061 : Sweep system tests HasRoutes patch061 patch061 := by
  apply Sweep.cell checked061
  intro s hs
  exact ⟨resolve checked061 verifiedUR_U061 s hs,
    resolve checked061 verifiedUL_U061 s hs⟩
lemma cell062 : Sweep system tests HasRoutes patch062 patch062 := by
  apply Sweep.cell checked062
  intro s hs
  exact ⟨resolve checked062 verifiedUR_U062 s hs,
    resolve checked062 verifiedUL_U062 s hs⟩
lemma cell063 : Sweep system tests HasRoutes patch063 patch063 := by
  apply Sweep.cell checked063
  intro s hs
  exact ⟨resolve checked063 verifiedUR_U063 s hs,
    resolve checked063 verifiedUL_U063 s hs⟩
lemma cell064 : Sweep system tests HasRoutes patch064 patch064 := by
  apply Sweep.cell checked064
  intro s hs
  exact ⟨resolve checked064 verifiedUR_U064 s hs,
    resolve checked064 verifiedUL_U064 s hs⟩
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
end PL01.Family.TwoQuery.Slate.Upper

import Papers.HazelSweep
import Papers.CedarBPath
import Papers.HazelB000
import Papers.HazelB001
import Papers.HazelB002
import Papers.HazelB003
import Papers.HazelB004
import Papers.HazelB005
import Papers.HazelB006
import Papers.HazelB007
import Papers.HazelB008
import Papers.HazelB009
import Papers.HazelB010
import Papers.HazelB011
import Papers.HazelB012
import Papers.HazelB013
import Papers.HazelB014
import Papers.HazelB015
import Papers.HazelB016
import Papers.HazelB017
import Papers.HazelB018
import Papers.HazelB019
import Papers.HazelB020
import Papers.HazelB021
import Papers.HazelB022
import Papers.HazelB023
import Papers.HazelB024
import Papers.HazelB025
import Papers.HazelB026
import Papers.HazelB027
import Papers.HazelB028
import Papers.HazelB029
import Papers.HazelB030
import Papers.HazelB031
import Papers.HazelB032
import Papers.HazelB033
import Papers.HazelB034
import Papers.HazelB035
import Papers.HazelB036
import Papers.HazelB037
import Papers.HazelB038
import Papers.HazelB039
import Papers.HazelB040
import Papers.HazelB041
import Papers.HazelB042
import Papers.HazelB043
import Papers.HazelB044
import Papers.HazelB045
import Papers.HazelB046
import Papers.HazelB047
import Papers.HazelB048
import Papers.HazelB049
import Papers.HazelB050
import Papers.HazelB051
import Papers.HazelB052
import Papers.HazelB053
import Papers.HazelB054
import Papers.HazelB055
import Papers.HazelB056
import Papers.HazelB057
namespace PL01.Family.TwoQuery.Slate.Beta
open Plane
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
def HasRoutes (e : ℝ) (v : Point cfg) :=
  (lawB3R.okay (args e v) ∧ lawB0L.okay (args e v)) ∨
  (lawB4R.okay (args e v) ∧ lawB0L.okay (args e v)) ∨
  (lawB5R.okay (args e v) ∧ lawB0L.okay (args e v)) ∨
  (lawB6R.okay (args e v) ∧ lawB0L.okay (args e v))
lemma cell000 : Sweep system tests HasRoutes patch000 patch000 := by
  apply Sweep.cell checked000
  intro s hs
  exact Or.inl (⟨resolve checked000 verifiedB3R_B000 s hs,
    resolve checked000 verifiedB0L_B000 s hs⟩)
lemma cell001 : Sweep system tests HasRoutes patch001 patch001 := by
  apply Sweep.cell checked001
  intro s hs
  exact Or.inl (⟨resolve checked001 verifiedB3R_B001 s hs,
    resolve checked001 verifiedB0L_B001 s hs⟩)
lemma cell002 : Sweep system tests HasRoutes patch002 patch002 := by
  apply Sweep.cell checked002
  intro s hs
  exact Or.inl (⟨resolve checked002 verifiedB3R_B002 s hs,
    resolve checked002 verifiedB0L_B002 s hs⟩)
lemma cell003 : Sweep system tests HasRoutes patch003 patch003 := by
  apply Sweep.cell checked003
  intro s hs
  exact Or.inl (⟨resolve checked003 verifiedB3R_B003 s hs,
    resolve checked003 verifiedB0L_B003 s hs⟩)
lemma cell004 : Sweep system tests HasRoutes patch004 patch004 := by
  apply Sweep.cell checked004
  intro s hs
  exact Or.inl (⟨resolve checked004 verifiedB3R_B004 s hs,
    resolve checked004 verifiedB0L_B004 s hs⟩)
lemma cell005 : Sweep system tests HasRoutes patch005 patch005 := by
  apply Sweep.cell checked005
  intro s hs
  exact Or.inl (⟨resolve checked005 verifiedB3R_B005 s hs,
    resolve checked005 verifiedB0L_B005 s hs⟩)
lemma cell006 : Sweep system tests HasRoutes patch006 patch006 := by
  apply Sweep.cell checked006
  intro s hs
  exact Or.inl (⟨resolve checked006 verifiedB3R_B006 s hs,
    resolve checked006 verifiedB0L_B006 s hs⟩)
lemma cell007 : Sweep system tests HasRoutes patch007 patch007 := by
  apply Sweep.cell checked007
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked007 verifiedB4R_B007 s hs,
    resolve checked007 verifiedB0L_B007 s hs⟩))
lemma cell008 : Sweep system tests HasRoutes patch008 patch008 := by
  apply Sweep.cell checked008
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked008 verifiedB4R_B008 s hs,
    resolve checked008 verifiedB0L_B008 s hs⟩))
lemma cell009 : Sweep system tests HasRoutes patch009 patch009 := by
  apply Sweep.cell checked009
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked009 verifiedB4R_B009 s hs,
    resolve checked009 verifiedB0L_B009 s hs⟩))
lemma cell010 : Sweep system tests HasRoutes patch010 patch010 := by
  apply Sweep.cell checked010
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked010 verifiedB4R_B010 s hs,
    resolve checked010 verifiedB0L_B010 s hs⟩))
lemma cell011 : Sweep system tests HasRoutes patch011 patch011 := by
  apply Sweep.cell checked011
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked011 verifiedB4R_B011 s hs,
    resolve checked011 verifiedB0L_B011 s hs⟩))
lemma cell012 : Sweep system tests HasRoutes patch012 patch012 := by
  apply Sweep.cell checked012
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked012 verifiedB4R_B012 s hs,
    resolve checked012 verifiedB0L_B012 s hs⟩))
lemma cell013 : Sweep system tests HasRoutes patch013 patch013 := by
  apply Sweep.cell checked013
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked013 verifiedB4R_B013 s hs,
    resolve checked013 verifiedB0L_B013 s hs⟩))
lemma cell014 : Sweep system tests HasRoutes patch014 patch014 := by
  apply Sweep.cell checked014
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked014 verifiedB4R_B014 s hs,
    resolve checked014 verifiedB0L_B014 s hs⟩))
lemma cell015 : Sweep system tests HasRoutes patch015 patch015 := by
  apply Sweep.cell checked015
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked015 verifiedB4R_B015 s hs,
    resolve checked015 verifiedB0L_B015 s hs⟩))
lemma cell016 : Sweep system tests HasRoutes patch016 patch016 := by
  apply Sweep.cell checked016
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked016 verifiedB4R_B016 s hs,
    resolve checked016 verifiedB0L_B016 s hs⟩))
lemma cell017 : Sweep system tests HasRoutes patch017 patch017 := by
  apply Sweep.cell checked017
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked017 verifiedB4R_B017 s hs,
    resolve checked017 verifiedB0L_B017 s hs⟩))
lemma cell018 : Sweep system tests HasRoutes patch018 patch018 := by
  apply Sweep.cell checked018
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked018 verifiedB4R_B018 s hs,
    resolve checked018 verifiedB0L_B018 s hs⟩))
lemma cell019 : Sweep system tests HasRoutes patch019 patch019 := by
  apply Sweep.cell checked019
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked019 verifiedB4R_B019 s hs,
    resolve checked019 verifiedB0L_B019 s hs⟩))
lemma cell020 : Sweep system tests HasRoutes patch020 patch020 := by
  apply Sweep.cell checked020
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked020 verifiedB4R_B020 s hs,
    resolve checked020 verifiedB0L_B020 s hs⟩))
lemma cell021 : Sweep system tests HasRoutes patch021 patch021 := by
  apply Sweep.cell checked021
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked021 verifiedB4R_B021 s hs,
    resolve checked021 verifiedB0L_B021 s hs⟩))
lemma cell022 : Sweep system tests HasRoutes patch022 patch022 := by
  apply Sweep.cell checked022
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked022 verifiedB4R_B022 s hs,
    resolve checked022 verifiedB0L_B022 s hs⟩))
lemma cell023 : Sweep system tests HasRoutes patch023 patch023 := by
  apply Sweep.cell checked023
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked023 verifiedB4R_B023 s hs,
    resolve checked023 verifiedB0L_B023 s hs⟩))
lemma cell024 : Sweep system tests HasRoutes patch024 patch024 := by
  apply Sweep.cell checked024
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked024 verifiedB4R_B024 s hs,
    resolve checked024 verifiedB0L_B024 s hs⟩))
lemma cell025 : Sweep system tests HasRoutes patch025 patch025 := by
  apply Sweep.cell checked025
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked025 verifiedB4R_B025 s hs,
    resolve checked025 verifiedB0L_B025 s hs⟩))
lemma cell026 : Sweep system tests HasRoutes patch026 patch026 := by
  apply Sweep.cell checked026
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked026 verifiedB4R_B026 s hs,
    resolve checked026 verifiedB0L_B026 s hs⟩))
lemma cell027 : Sweep system tests HasRoutes patch027 patch027 := by
  apply Sweep.cell checked027
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked027 verifiedB4R_B027 s hs,
    resolve checked027 verifiedB0L_B027 s hs⟩))
lemma cell028 : Sweep system tests HasRoutes patch028 patch028 := by
  apply Sweep.cell checked028
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked028 verifiedB4R_B028 s hs,
    resolve checked028 verifiedB0L_B028 s hs⟩))
lemma cell029 : Sweep system tests HasRoutes patch029 patch029 := by
  apply Sweep.cell checked029
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked029 verifiedB4R_B029 s hs,
    resolve checked029 verifiedB0L_B029 s hs⟩))
lemma cell030 : Sweep system tests HasRoutes patch030 patch030 := by
  apply Sweep.cell checked030
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked030 verifiedB4R_B030 s hs,
    resolve checked030 verifiedB0L_B030 s hs⟩))
lemma cell031 : Sweep system tests HasRoutes patch031 patch031 := by
  apply Sweep.cell checked031
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked031 verifiedB4R_B031 s hs,
    resolve checked031 verifiedB0L_B031 s hs⟩))
lemma cell032 : Sweep system tests HasRoutes patch032 patch032 := by
  apply Sweep.cell checked032
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked032 verifiedB4R_B032 s hs,
    resolve checked032 verifiedB0L_B032 s hs⟩))
lemma cell033 : Sweep system tests HasRoutes patch033 patch033 := by
  apply Sweep.cell checked033
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked033 verifiedB4R_B033 s hs,
    resolve checked033 verifiedB0L_B033 s hs⟩))
lemma cell034 : Sweep system tests HasRoutes patch034 patch034 := by
  apply Sweep.cell checked034
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked034 verifiedB4R_B034 s hs,
    resolve checked034 verifiedB0L_B034 s hs⟩))
lemma cell035 : Sweep system tests HasRoutes patch035 patch035 := by
  apply Sweep.cell checked035
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked035 verifiedB4R_B035 s hs,
    resolve checked035 verifiedB0L_B035 s hs⟩))
lemma cell036 : Sweep system tests HasRoutes patch036 patch036 := by
  apply Sweep.cell checked036
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked036 verifiedB4R_B036 s hs,
    resolve checked036 verifiedB0L_B036 s hs⟩))
lemma cell037 : Sweep system tests HasRoutes patch037 patch037 := by
  apply Sweep.cell checked037
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked037 verifiedB5R_B037 s hs,
    resolve checked037 verifiedB0L_B037 s hs⟩)))
lemma cell038 : Sweep system tests HasRoutes patch038 patch038 := by
  apply Sweep.cell checked038
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked038 verifiedB5R_B038 s hs,
    resolve checked038 verifiedB0L_B038 s hs⟩)))
lemma cell039 : Sweep system tests HasRoutes patch039 patch039 := by
  apply Sweep.cell checked039
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked039 verifiedB5R_B039 s hs,
    resolve checked039 verifiedB0L_B039 s hs⟩)))
lemma cell040 : Sweep system tests HasRoutes patch040 patch040 := by
  apply Sweep.cell checked040
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked040 verifiedB5R_B040 s hs,
    resolve checked040 verifiedB0L_B040 s hs⟩)))
lemma cell041 : Sweep system tests HasRoutes patch041 patch041 := by
  apply Sweep.cell checked041
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked041 verifiedB5R_B041 s hs,
    resolve checked041 verifiedB0L_B041 s hs⟩)))
lemma cell042 : Sweep system tests HasRoutes patch042 patch042 := by
  apply Sweep.cell checked042
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked042 verifiedB5R_B042 s hs,
    resolve checked042 verifiedB0L_B042 s hs⟩)))
lemma cell043 : Sweep system tests HasRoutes patch043 patch043 := by
  apply Sweep.cell checked043
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked043 verifiedB5R_B043 s hs,
    resolve checked043 verifiedB0L_B043 s hs⟩)))
lemma cell044 : Sweep system tests HasRoutes patch044 patch044 := by
  apply Sweep.cell checked044
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked044 verifiedB5R_B044 s hs,
    resolve checked044 verifiedB0L_B044 s hs⟩)))
lemma cell045 : Sweep system tests HasRoutes patch045 patch045 := by
  apply Sweep.cell checked045
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked045 verifiedB5R_B045 s hs,
    resolve checked045 verifiedB0L_B045 s hs⟩)))
lemma cell046 : Sweep system tests HasRoutes patch046 patch046 := by
  apply Sweep.cell checked046
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked046 verifiedB5R_B046 s hs,
    resolve checked046 verifiedB0L_B046 s hs⟩)))
lemma cell047 : Sweep system tests HasRoutes patch047 patch047 := by
  apply Sweep.cell checked047
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked047 verifiedB5R_B047 s hs,
    resolve checked047 verifiedB0L_B047 s hs⟩)))
lemma cell048 : Sweep system tests HasRoutes patch048 patch048 := by
  apply Sweep.cell checked048
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked048 verifiedB5R_B048 s hs,
    resolve checked048 verifiedB0L_B048 s hs⟩)))
lemma cell049 : Sweep system tests HasRoutes patch049 patch049 := by
  apply Sweep.cell checked049
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked049 verifiedB5R_B049 s hs,
    resolve checked049 verifiedB0L_B049 s hs⟩)))
lemma cell050 : Sweep system tests HasRoutes patch050 patch050 := by
  apply Sweep.cell checked050
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked050 verifiedB5R_B050 s hs,
    resolve checked050 verifiedB0L_B050 s hs⟩)))
lemma cell051 : Sweep system tests HasRoutes patch051 patch051 := by
  apply Sweep.cell checked051
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked051 verifiedB5R_B051 s hs,
    resolve checked051 verifiedB0L_B051 s hs⟩)))
lemma cell052 : Sweep system tests HasRoutes patch052 patch052 := by
  apply Sweep.cell checked052
  intro s hs
  exact Or.inr (Or.inr (Or.inl (⟨resolve checked052 verifiedB5R_B052 s hs,
    resolve checked052 verifiedB0L_B052 s hs⟩)))
lemma cell053 : Sweep system tests HasRoutes patch053 patch053 := by
  apply Sweep.cell checked053
  intro s hs
  exact Or.inr (Or.inr (Or.inr (⟨resolve checked053 verifiedB6R_B053 s hs,
    resolve checked053 verifiedB0L_B053 s hs⟩)))
lemma cell054 : Sweep system tests HasRoutes patch054 patch054 := by
  apply Sweep.cell checked054
  intro s hs
  exact Or.inr (Or.inr (Or.inr (⟨resolve checked054 verifiedB6R_B054 s hs,
    resolve checked054 verifiedB0L_B054 s hs⟩)))
lemma cell055 : Sweep system tests HasRoutes patch055 patch055 := by
  apply Sweep.cell checked055
  intro s hs
  exact Or.inr (Or.inr (Or.inr (⟨resolve checked055 verifiedB6R_B055 s hs,
    resolve checked055 verifiedB0L_B055 s hs⟩)))
lemma cell056 : Sweep system tests HasRoutes patch056 patch056 := by
  apply Sweep.cell checked056
  intro s hs
  exact Or.inr (Or.inr (Or.inr (⟨resolve checked056 verifiedB6R_B056 s hs,
    resolve checked056 verifiedB0L_B056 s hs⟩)))
lemma cell057 : Sweep system tests HasRoutes patch057 patch057 := by
  apply Sweep.cell checked057
  intro s hs
  exact Or.inr (Or.inr (Or.inr (⟨resolve checked057 verifiedB6R_B057 s hs,
    resolve checked057 verifiedB0L_B057 s hs⟩)))
lemma flow000_001 : Sweep system tests HasRoutes patch000 patch001 :=
  Sweep.join cell000 cell001 (by unfold Patch.touches;decide +kernel) edge000
lemma flow002_003 : Sweep system tests HasRoutes patch002 patch003 :=
  Sweep.join cell002 cell003 (by unfold Patch.touches;decide +kernel) edge002
lemma flow000_003 : Sweep system tests HasRoutes patch000 patch003 :=
  Sweep.join flow000_001 flow002_003 (by unfold Patch.touches;decide +kernel) edge001
lemma flow004_005 : Sweep system tests HasRoutes patch004 patch005 :=
  Sweep.join cell004 cell005 (by unfold Patch.touches;decide +kernel) edge004
lemma flow006_007 : Sweep system tests HasRoutes patch006 patch007 :=
  Sweep.join cell006 cell007 (by unfold Patch.touches;decide +kernel) edge006
lemma flow004_007 : Sweep system tests HasRoutes patch004 patch007 :=
  Sweep.join flow004_005 flow006_007 (by unfold Patch.touches;decide +kernel) edge005
lemma flow000_007 : Sweep system tests HasRoutes patch000 patch007 :=
  Sweep.join flow000_003 flow004_007 (by unfold Patch.touches;decide +kernel) edge003
lemma flow008_009 : Sweep system tests HasRoutes patch008 patch009 :=
  Sweep.join cell008 cell009 (by unfold Patch.touches;decide +kernel) edge008
lemma flow010_011 : Sweep system tests HasRoutes patch010 patch011 :=
  Sweep.join cell010 cell011 (by unfold Patch.touches;decide +kernel) edge010
lemma flow008_011 : Sweep system tests HasRoutes patch008 patch011 :=
  Sweep.join flow008_009 flow010_011 (by unfold Patch.touches;decide +kernel) edge009
lemma flow012_013 : Sweep system tests HasRoutes patch012 patch013 :=
  Sweep.join cell012 cell013 (by unfold Patch.touches;decide +kernel) edge012
lemma flow012_014 : Sweep system tests HasRoutes patch012 patch014 :=
  Sweep.join flow012_013 cell014 (by unfold Patch.touches;decide +kernel) edge013
lemma flow008_014 : Sweep system tests HasRoutes patch008 patch014 :=
  Sweep.join flow008_011 flow012_014 (by unfold Patch.touches;decide +kernel) edge011
lemma flow000_014 : Sweep system tests HasRoutes patch000 patch014 :=
  Sweep.join flow000_007 flow008_014 (by unfold Patch.touches;decide +kernel) edge007
lemma flow015_016 : Sweep system tests HasRoutes patch015 patch016 :=
  Sweep.join cell015 cell016 (by unfold Patch.touches;decide +kernel) edge015
lemma flow017_018 : Sweep system tests HasRoutes patch017 patch018 :=
  Sweep.join cell017 cell018 (by unfold Patch.touches;decide +kernel) edge017
lemma flow015_018 : Sweep system tests HasRoutes patch015 patch018 :=
  Sweep.join flow015_016 flow017_018 (by unfold Patch.touches;decide +kernel) edge016
lemma flow019_020 : Sweep system tests HasRoutes patch019 patch020 :=
  Sweep.join cell019 cell020 (by unfold Patch.touches;decide +kernel) edge019
lemma flow019_021 : Sweep system tests HasRoutes patch019 patch021 :=
  Sweep.join flow019_020 cell021 (by unfold Patch.touches;decide +kernel) edge020
lemma flow015_021 : Sweep system tests HasRoutes patch015 patch021 :=
  Sweep.join flow015_018 flow019_021 (by unfold Patch.touches;decide +kernel) edge018
lemma flow022_023 : Sweep system tests HasRoutes patch022 patch023 :=
  Sweep.join cell022 cell023 (by unfold Patch.touches;decide +kernel) edge022
lemma flow024_025 : Sweep system tests HasRoutes patch024 patch025 :=
  Sweep.join cell024 cell025 (by unfold Patch.touches;decide +kernel) edge024
lemma flow022_025 : Sweep system tests HasRoutes patch022 patch025 :=
  Sweep.join flow022_023 flow024_025 (by unfold Patch.touches;decide +kernel) edge023
lemma flow026_027 : Sweep system tests HasRoutes patch026 patch027 :=
  Sweep.join cell026 cell027 (by unfold Patch.touches;decide +kernel) edge026
lemma flow026_028 : Sweep system tests HasRoutes patch026 patch028 :=
  Sweep.join flow026_027 cell028 (by unfold Patch.touches;decide +kernel) edge027
lemma flow022_028 : Sweep system tests HasRoutes patch022 patch028 :=
  Sweep.join flow022_025 flow026_028 (by unfold Patch.touches;decide +kernel) edge025
lemma flow015_028 : Sweep system tests HasRoutes patch015 patch028 :=
  Sweep.join flow015_021 flow022_028 (by unfold Patch.touches;decide +kernel) edge021
lemma flow000_028 : Sweep system tests HasRoutes patch000 patch028 :=
  Sweep.join flow000_014 flow015_028 (by unfold Patch.touches;decide +kernel) edge014
lemma flow029_030 : Sweep system tests HasRoutes patch029 patch030 :=
  Sweep.join cell029 cell030 (by unfold Patch.touches;decide +kernel) edge029
lemma flow031_032 : Sweep system tests HasRoutes patch031 patch032 :=
  Sweep.join cell031 cell032 (by unfold Patch.touches;decide +kernel) edge031
lemma flow029_032 : Sweep system tests HasRoutes patch029 patch032 :=
  Sweep.join flow029_030 flow031_032 (by unfold Patch.touches;decide +kernel) edge030
lemma flow033_034 : Sweep system tests HasRoutes patch033 patch034 :=
  Sweep.join cell033 cell034 (by unfold Patch.touches;decide +kernel) edge033
lemma flow035_036 : Sweep system tests HasRoutes patch035 patch036 :=
  Sweep.join cell035 cell036 (by unfold Patch.touches;decide +kernel) edge035
lemma flow033_036 : Sweep system tests HasRoutes patch033 patch036 :=
  Sweep.join flow033_034 flow035_036 (by unfold Patch.touches;decide +kernel) edge034
lemma flow029_036 : Sweep system tests HasRoutes patch029 patch036 :=
  Sweep.join flow029_032 flow033_036 (by unfold Patch.touches;decide +kernel) edge032
lemma flow037_038 : Sweep system tests HasRoutes patch037 patch038 :=
  Sweep.join cell037 cell038 (by unfold Patch.touches;decide +kernel) edge037
lemma flow039_040 : Sweep system tests HasRoutes patch039 patch040 :=
  Sweep.join cell039 cell040 (by unfold Patch.touches;decide +kernel) edge039
lemma flow037_040 : Sweep system tests HasRoutes patch037 patch040 :=
  Sweep.join flow037_038 flow039_040 (by unfold Patch.touches;decide +kernel) edge038
lemma flow041_042 : Sweep system tests HasRoutes patch041 patch042 :=
  Sweep.join cell041 cell042 (by unfold Patch.touches;decide +kernel) edge041
lemma flow041_043 : Sweep system tests HasRoutes patch041 patch043 :=
  Sweep.join flow041_042 cell043 (by unfold Patch.touches;decide +kernel) edge042
lemma flow037_043 : Sweep system tests HasRoutes patch037 patch043 :=
  Sweep.join flow037_040 flow041_043 (by unfold Patch.touches;decide +kernel) edge040
lemma flow029_043 : Sweep system tests HasRoutes patch029 patch043 :=
  Sweep.join flow029_036 flow037_043 (by unfold Patch.touches;decide +kernel) edge036
lemma flow044_045 : Sweep system tests HasRoutes patch044 patch045 :=
  Sweep.join cell044 cell045 (by unfold Patch.touches;decide +kernel) edge044
lemma flow046_047 : Sweep system tests HasRoutes patch046 patch047 :=
  Sweep.join cell046 cell047 (by unfold Patch.touches;decide +kernel) edge046
lemma flow044_047 : Sweep system tests HasRoutes patch044 patch047 :=
  Sweep.join flow044_045 flow046_047 (by unfold Patch.touches;decide +kernel) edge045
lemma flow048_049 : Sweep system tests HasRoutes patch048 patch049 :=
  Sweep.join cell048 cell049 (by unfold Patch.touches;decide +kernel) edge048
lemma flow048_050 : Sweep system tests HasRoutes patch048 patch050 :=
  Sweep.join flow048_049 cell050 (by unfold Patch.touches;decide +kernel) edge049
lemma flow044_050 : Sweep system tests HasRoutes patch044 patch050 :=
  Sweep.join flow044_047 flow048_050 (by unfold Patch.touches;decide +kernel) edge047
lemma flow051_052 : Sweep system tests HasRoutes patch051 patch052 :=
  Sweep.join cell051 cell052 (by unfold Patch.touches;decide +kernel) edge051
lemma flow053_054 : Sweep system tests HasRoutes patch053 patch054 :=
  Sweep.join cell053 cell054 (by unfold Patch.touches;decide +kernel) edge053
lemma flow051_054 : Sweep system tests HasRoutes patch051 patch054 :=
  Sweep.join flow051_052 flow053_054 (by unfold Patch.touches;decide +kernel) edge052
lemma flow055_056 : Sweep system tests HasRoutes patch055 patch056 :=
  Sweep.join cell055 cell056 (by unfold Patch.touches;decide +kernel) edge055
lemma flow055_057 : Sweep system tests HasRoutes patch055 patch057 :=
  Sweep.join flow055_056 cell057 (by unfold Patch.touches;decide +kernel) edge056
lemma flow051_057 : Sweep system tests HasRoutes patch051 patch057 :=
  Sweep.join flow051_054 flow055_057 (by unfold Patch.touches;decide +kernel) edge054
lemma flow044_057 : Sweep system tests HasRoutes patch044 patch057 :=
  Sweep.join flow044_050 flow051_057 (by unfold Patch.touches;decide +kernel) edge050
lemma flow029_057 : Sweep system tests HasRoutes patch029 patch057 :=
  Sweep.join flow029_043 flow044_057 (by unfold Patch.touches;decide +kernel) edge043
lemma flow000_057 : Sweep system tests HasRoutes patch000 patch057 :=
  Sweep.join flow000_028 flow029_057 (by unfold Patch.touches;decide +kernel) edge028
theorem routes {s : ℝ} (hs : s∈Set.Icc (3694/16384:ℝ) (6390/16384)) : HasRoutes s (path s) := by
  rw [← first,← last] at hs
  exact flow000_057.transfer part000_057 hs
end PL01.Family.TwoQuery.Slate.Beta

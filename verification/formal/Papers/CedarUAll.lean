import Papers.CedarGlue
import Papers.CedarUMeet
namespace PL01.Family.TwoQuery.Slate.Upper
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
lemma part000_001 : Strip system tests patch000 patch001 :=
  Strip.append checked000.strip checked001.strip (by unfold Patch.touches;decide +kernel) edge000
lemma part000_002 : Strip system tests patch000 patch002 :=
  Strip.append part000_001 checked002.strip (by unfold Patch.touches;decide +kernel) edge001
lemma part003_004 : Strip system tests patch003 patch004 :=
  Strip.append checked003.strip checked004.strip (by unfold Patch.touches;decide +kernel) edge003
lemma part000_004 : Strip system tests patch000 patch004 :=
  Strip.append part000_002 part003_004 (by unfold Patch.touches;decide +kernel) edge002
lemma part005_006 : Strip system tests patch005 patch006 :=
  Strip.append checked005.strip checked006.strip (by unfold Patch.touches;decide +kernel) edge005
lemma part007_008 : Strip system tests patch007 patch008 :=
  Strip.append checked007.strip checked008.strip (by unfold Patch.touches;decide +kernel) edge007
lemma part005_008 : Strip system tests patch005 patch008 :=
  Strip.append part005_006 part007_008 (by unfold Patch.touches;decide +kernel) edge006
lemma part000_008 : Strip system tests patch000 patch008 :=
  Strip.append part000_004 part005_008 (by unfold Patch.touches;decide +kernel) edge004
lemma part009_010 : Strip system tests patch009 patch010 :=
  Strip.append checked009.strip checked010.strip (by unfold Patch.touches;decide +kernel) edge009
lemma part011_012 : Strip system tests patch011 patch012 :=
  Strip.append checked011.strip checked012.strip (by unfold Patch.touches;decide +kernel) edge011
lemma part009_012 : Strip system tests patch009 patch012 :=
  Strip.append part009_010 part011_012 (by unfold Patch.touches;decide +kernel) edge010
lemma part013_014 : Strip system tests patch013 patch014 :=
  Strip.append checked013.strip checked014.strip (by unfold Patch.touches;decide +kernel) edge013
lemma part015_016 : Strip system tests patch015 patch016 :=
  Strip.append checked015.strip checked016.strip (by unfold Patch.touches;decide +kernel) edge015
lemma part013_016 : Strip system tests patch013 patch016 :=
  Strip.append part013_014 part015_016 (by unfold Patch.touches;decide +kernel) edge014
lemma part009_016 : Strip system tests patch009 patch016 :=
  Strip.append part009_012 part013_016 (by unfold Patch.touches;decide +kernel) edge012
lemma part000_016 : Strip system tests patch000 patch016 :=
  Strip.append part000_008 part009_016 (by unfold Patch.touches;decide +kernel) edge008
lemma part017_018 : Strip system tests patch017 patch018 :=
  Strip.append checked017.strip checked018.strip (by unfold Patch.touches;decide +kernel) edge017
lemma part019_020 : Strip system tests patch019 patch020 :=
  Strip.append checked019.strip checked020.strip (by unfold Patch.touches;decide +kernel) edge019
lemma part017_020 : Strip system tests patch017 patch020 :=
  Strip.append part017_018 part019_020 (by unfold Patch.touches;decide +kernel) edge018
lemma part021_022 : Strip system tests patch021 patch022 :=
  Strip.append checked021.strip checked022.strip (by unfold Patch.touches;decide +kernel) edge021
lemma part023_024 : Strip system tests patch023 patch024 :=
  Strip.append checked023.strip checked024.strip (by unfold Patch.touches;decide +kernel) edge023
lemma part021_024 : Strip system tests patch021 patch024 :=
  Strip.append part021_022 part023_024 (by unfold Patch.touches;decide +kernel) edge022
lemma part017_024 : Strip system tests patch017 patch024 :=
  Strip.append part017_020 part021_024 (by unfold Patch.touches;decide +kernel) edge020
lemma part025_026 : Strip system tests patch025 patch026 :=
  Strip.append checked025.strip checked026.strip (by unfold Patch.touches;decide +kernel) edge025
lemma part027_028 : Strip system tests patch027 patch028 :=
  Strip.append checked027.strip checked028.strip (by unfold Patch.touches;decide +kernel) edge027
lemma part025_028 : Strip system tests patch025 patch028 :=
  Strip.append part025_026 part027_028 (by unfold Patch.touches;decide +kernel) edge026
lemma part029_030 : Strip system tests patch029 patch030 :=
  Strip.append checked029.strip checked030.strip (by unfold Patch.touches;decide +kernel) edge029
lemma part031_032 : Strip system tests patch031 patch032 :=
  Strip.append checked031.strip checked032.strip (by unfold Patch.touches;decide +kernel) edge031
lemma part029_032 : Strip system tests patch029 patch032 :=
  Strip.append part029_030 part031_032 (by unfold Patch.touches;decide +kernel) edge030
lemma part025_032 : Strip system tests patch025 patch032 :=
  Strip.append part025_028 part029_032 (by unfold Patch.touches;decide +kernel) edge028
lemma part017_032 : Strip system tests patch017 patch032 :=
  Strip.append part017_024 part025_032 (by unfold Patch.touches;decide +kernel) edge024
lemma part000_032 : Strip system tests patch000 patch032 :=
  Strip.append part000_016 part017_032 (by unfold Patch.touches;decide +kernel) edge016
lemma part033_034 : Strip system tests patch033 patch034 :=
  Strip.append checked033.strip checked034.strip (by unfold Patch.touches;decide +kernel) edge033
lemma part035_036 : Strip system tests patch035 patch036 :=
  Strip.append checked035.strip checked036.strip (by unfold Patch.touches;decide +kernel) edge035
lemma part033_036 : Strip system tests patch033 patch036 :=
  Strip.append part033_034 part035_036 (by unfold Patch.touches;decide +kernel) edge034
lemma part037_038 : Strip system tests patch037 patch038 :=
  Strip.append checked037.strip checked038.strip (by unfold Patch.touches;decide +kernel) edge037
lemma part039_040 : Strip system tests patch039 patch040 :=
  Strip.append checked039.strip checked040.strip (by unfold Patch.touches;decide +kernel) edge039
lemma part037_040 : Strip system tests patch037 patch040 :=
  Strip.append part037_038 part039_040 (by unfold Patch.touches;decide +kernel) edge038
lemma part033_040 : Strip system tests patch033 patch040 :=
  Strip.append part033_036 part037_040 (by unfold Patch.touches;decide +kernel) edge036
lemma part041_042 : Strip system tests patch041 patch042 :=
  Strip.append checked041.strip checked042.strip (by unfold Patch.touches;decide +kernel) edge041
lemma part043_044 : Strip system tests patch043 patch044 :=
  Strip.append checked043.strip checked044.strip (by unfold Patch.touches;decide +kernel) edge043
lemma part041_044 : Strip system tests patch041 patch044 :=
  Strip.append part041_042 part043_044 (by unfold Patch.touches;decide +kernel) edge042
lemma part045_046 : Strip system tests patch045 patch046 :=
  Strip.append checked045.strip checked046.strip (by unfold Patch.touches;decide +kernel) edge045
lemma part047_048 : Strip system tests patch047 patch048 :=
  Strip.append checked047.strip checked048.strip (by unfold Patch.touches;decide +kernel) edge047
lemma part045_048 : Strip system tests patch045 patch048 :=
  Strip.append part045_046 part047_048 (by unfold Patch.touches;decide +kernel) edge046
lemma part041_048 : Strip system tests patch041 patch048 :=
  Strip.append part041_044 part045_048 (by unfold Patch.touches;decide +kernel) edge044
lemma part033_048 : Strip system tests patch033 patch048 :=
  Strip.append part033_040 part041_048 (by unfold Patch.touches;decide +kernel) edge040
lemma part049_050 : Strip system tests patch049 patch050 :=
  Strip.append checked049.strip checked050.strip (by unfold Patch.touches;decide +kernel) edge049
lemma part051_052 : Strip system tests patch051 patch052 :=
  Strip.append checked051.strip checked052.strip (by unfold Patch.touches;decide +kernel) edge051
lemma part049_052 : Strip system tests patch049 patch052 :=
  Strip.append part049_050 part051_052 (by unfold Patch.touches;decide +kernel) edge050
lemma part053_054 : Strip system tests patch053 patch054 :=
  Strip.append checked053.strip checked054.strip (by unfold Patch.touches;decide +kernel) edge053
lemma part055_056 : Strip system tests patch055 patch056 :=
  Strip.append checked055.strip checked056.strip (by unfold Patch.touches;decide +kernel) edge055
lemma part053_056 : Strip system tests patch053 patch056 :=
  Strip.append part053_054 part055_056 (by unfold Patch.touches;decide +kernel) edge054
lemma part049_056 : Strip system tests patch049 patch056 :=
  Strip.append part049_052 part053_056 (by unfold Patch.touches;decide +kernel) edge052
lemma part057_058 : Strip system tests patch057 patch058 :=
  Strip.append checked057.strip checked058.strip (by unfold Patch.touches;decide +kernel) edge057
lemma part059_060 : Strip system tests patch059 patch060 :=
  Strip.append checked059.strip checked060.strip (by unfold Patch.touches;decide +kernel) edge059
lemma part057_060 : Strip system tests patch057 patch060 :=
  Strip.append part057_058 part059_060 (by unfold Patch.touches;decide +kernel) edge058
lemma part061_062 : Strip system tests patch061 patch062 :=
  Strip.append checked061.strip checked062.strip (by unfold Patch.touches;decide +kernel) edge061
lemma part063_064 : Strip system tests patch063 patch064 :=
  Strip.append checked063.strip checked064.strip (by unfold Patch.touches;decide +kernel) edge063
lemma part061_064 : Strip system tests patch061 patch064 :=
  Strip.append part061_062 part063_064 (by unfold Patch.touches;decide +kernel) edge062
lemma part057_064 : Strip system tests patch057 patch064 :=
  Strip.append part057_060 part061_064 (by unfold Patch.touches;decide +kernel) edge060
lemma part049_064 : Strip system tests patch049 patch064 :=
  Strip.append part049_056 part057_064 (by unfold Patch.touches;decide +kernel) edge056
lemma part033_064 : Strip system tests patch033 patch064 :=
  Strip.append part033_048 part049_064 (by unfold Patch.touches;decide +kernel) edge048
lemma part000_064 : Strip system tests patch000 patch064 :=
  Strip.append part000_032 part033_064 (by unfold Patch.touches;decide +kernel) edge032
theorem covered : FamilyOn cfg system tests patch000.left patch064.right := part000_064.family
end PL01.Family.TwoQuery.Slate.Upper

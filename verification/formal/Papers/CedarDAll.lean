import Papers.CedarGlue
import Papers.CedarDMeet
namespace PL01.Family.TwoQuery.Slate.Delta
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
lemma part000_001 : Strip system tests patch000 patch001 :=
  Strip.append checked000.strip checked001.strip (by unfold Patch.touches;decide +kernel) edge000
lemma part002_003 : Strip system tests patch002 patch003 :=
  Strip.append checked002.strip checked003.strip (by unfold Patch.touches;decide +kernel) edge002
lemma part000_003 : Strip system tests patch000 patch003 :=
  Strip.append part000_001 part002_003 (by unfold Patch.touches;decide +kernel) edge001
lemma part004_005 : Strip system tests patch004 patch005 :=
  Strip.append checked004.strip checked005.strip (by unfold Patch.touches;decide +kernel) edge004
lemma part006_007 : Strip system tests patch006 patch007 :=
  Strip.append checked006.strip checked007.strip (by unfold Patch.touches;decide +kernel) edge006
lemma part004_007 : Strip system tests patch004 patch007 :=
  Strip.append part004_005 part006_007 (by unfold Patch.touches;decide +kernel) edge005
lemma part000_007 : Strip system tests patch000 patch007 :=
  Strip.append part000_003 part004_007 (by unfold Patch.touches;decide +kernel) edge003
lemma part008_009 : Strip system tests patch008 patch009 :=
  Strip.append checked008.strip checked009.strip (by unfold Patch.touches;decide +kernel) edge008
lemma part010_011 : Strip system tests patch010 patch011 :=
  Strip.append checked010.strip checked011.strip (by unfold Patch.touches;decide +kernel) edge010
lemma part008_011 : Strip system tests patch008 patch011 :=
  Strip.append part008_009 part010_011 (by unfold Patch.touches;decide +kernel) edge009
lemma part012_013 : Strip system tests patch012 patch013 :=
  Strip.append checked012.strip checked013.strip (by unfold Patch.touches;decide +kernel) edge012
lemma part012_014 : Strip system tests patch012 patch014 :=
  Strip.append part012_013 checked014.strip (by unfold Patch.touches;decide +kernel) edge013
lemma part008_014 : Strip system tests patch008 patch014 :=
  Strip.append part008_011 part012_014 (by unfold Patch.touches;decide +kernel) edge011
lemma part000_014 : Strip system tests patch000 patch014 :=
  Strip.append part000_007 part008_014 (by unfold Patch.touches;decide +kernel) edge007
lemma part015_016 : Strip system tests patch015 patch016 :=
  Strip.append checked015.strip checked016.strip (by unfold Patch.touches;decide +kernel) edge015
lemma part017_018 : Strip system tests patch017 patch018 :=
  Strip.append checked017.strip checked018.strip (by unfold Patch.touches;decide +kernel) edge017
lemma part015_018 : Strip system tests patch015 patch018 :=
  Strip.append part015_016 part017_018 (by unfold Patch.touches;decide +kernel) edge016
lemma part019_020 : Strip system tests patch019 patch020 :=
  Strip.append checked019.strip checked020.strip (by unfold Patch.touches;decide +kernel) edge019
lemma part019_021 : Strip system tests patch019 patch021 :=
  Strip.append part019_020 checked021.strip (by unfold Patch.touches;decide +kernel) edge020
lemma part015_021 : Strip system tests patch015 patch021 :=
  Strip.append part015_018 part019_021 (by unfold Patch.touches;decide +kernel) edge018
lemma part022_023 : Strip system tests patch022 patch023 :=
  Strip.append checked022.strip checked023.strip (by unfold Patch.touches;decide +kernel) edge022
lemma part024_025 : Strip system tests patch024 patch025 :=
  Strip.append checked024.strip checked025.strip (by unfold Patch.touches;decide +kernel) edge024
lemma part022_025 : Strip system tests patch022 patch025 :=
  Strip.append part022_023 part024_025 (by unfold Patch.touches;decide +kernel) edge023
lemma part026_027 : Strip system tests patch026 patch027 :=
  Strip.append checked026.strip checked027.strip (by unfold Patch.touches;decide +kernel) edge026
lemma part026_028 : Strip system tests patch026 patch028 :=
  Strip.append part026_027 checked028.strip (by unfold Patch.touches;decide +kernel) edge027
lemma part022_028 : Strip system tests patch022 patch028 :=
  Strip.append part022_025 part026_028 (by unfold Patch.touches;decide +kernel) edge025
lemma part015_028 : Strip system tests patch015 patch028 :=
  Strip.append part015_021 part022_028 (by unfold Patch.touches;decide +kernel) edge021
lemma part000_028 : Strip system tests patch000 patch028 :=
  Strip.append part000_014 part015_028 (by unfold Patch.touches;decide +kernel) edge014
lemma part029_030 : Strip system tests patch029 patch030 :=
  Strip.append checked029.strip checked030.strip (by unfold Patch.touches;decide +kernel) edge029
lemma part031_032 : Strip system tests patch031 patch032 :=
  Strip.append checked031.strip checked032.strip (by unfold Patch.touches;decide +kernel) edge031
lemma part029_032 : Strip system tests patch029 patch032 :=
  Strip.append part029_030 part031_032 (by unfold Patch.touches;decide +kernel) edge030
lemma part033_034 : Strip system tests patch033 patch034 :=
  Strip.append checked033.strip checked034.strip (by unfold Patch.touches;decide +kernel) edge033
lemma part035_036 : Strip system tests patch035 patch036 :=
  Strip.append checked035.strip checked036.strip (by unfold Patch.touches;decide +kernel) edge035
lemma part033_036 : Strip system tests patch033 patch036 :=
  Strip.append part033_034 part035_036 (by unfold Patch.touches;decide +kernel) edge034
lemma part029_036 : Strip system tests patch029 patch036 :=
  Strip.append part029_032 part033_036 (by unfold Patch.touches;decide +kernel) edge032
lemma part037_038 : Strip system tests patch037 patch038 :=
  Strip.append checked037.strip checked038.strip (by unfold Patch.touches;decide +kernel) edge037
lemma part039_040 : Strip system tests patch039 patch040 :=
  Strip.append checked039.strip checked040.strip (by unfold Patch.touches;decide +kernel) edge039
lemma part037_040 : Strip system tests patch037 patch040 :=
  Strip.append part037_038 part039_040 (by unfold Patch.touches;decide +kernel) edge038
lemma part041_042 : Strip system tests patch041 patch042 :=
  Strip.append checked041.strip checked042.strip (by unfold Patch.touches;decide +kernel) edge041
lemma part041_043 : Strip system tests patch041 patch043 :=
  Strip.append part041_042 checked043.strip (by unfold Patch.touches;decide +kernel) edge042
lemma part037_043 : Strip system tests patch037 patch043 :=
  Strip.append part037_040 part041_043 (by unfold Patch.touches;decide +kernel) edge040
lemma part029_043 : Strip system tests patch029 patch043 :=
  Strip.append part029_036 part037_043 (by unfold Patch.touches;decide +kernel) edge036
lemma part044_045 : Strip system tests patch044 patch045 :=
  Strip.append checked044.strip checked045.strip (by unfold Patch.touches;decide +kernel) edge044
lemma part046_047 : Strip system tests patch046 patch047 :=
  Strip.append checked046.strip checked047.strip (by unfold Patch.touches;decide +kernel) edge046
lemma part044_047 : Strip system tests patch044 patch047 :=
  Strip.append part044_045 part046_047 (by unfold Patch.touches;decide +kernel) edge045
lemma part048_049 : Strip system tests patch048 patch049 :=
  Strip.append checked048.strip checked049.strip (by unfold Patch.touches;decide +kernel) edge048
lemma part048_050 : Strip system tests patch048 patch050 :=
  Strip.append part048_049 checked050.strip (by unfold Patch.touches;decide +kernel) edge049
lemma part044_050 : Strip system tests patch044 patch050 :=
  Strip.append part044_047 part048_050 (by unfold Patch.touches;decide +kernel) edge047
lemma part051_052 : Strip system tests patch051 patch052 :=
  Strip.append checked051.strip checked052.strip (by unfold Patch.touches;decide +kernel) edge051
lemma part053_054 : Strip system tests patch053 patch054 :=
  Strip.append checked053.strip checked054.strip (by unfold Patch.touches;decide +kernel) edge053
lemma part051_054 : Strip system tests patch051 patch054 :=
  Strip.append part051_052 part053_054 (by unfold Patch.touches;decide +kernel) edge052
lemma part055_056 : Strip system tests patch055 patch056 :=
  Strip.append checked055.strip checked056.strip (by unfold Patch.touches;decide +kernel) edge055
lemma part055_057 : Strip system tests patch055 patch057 :=
  Strip.append part055_056 checked057.strip (by unfold Patch.touches;decide +kernel) edge056
lemma part051_057 : Strip system tests patch051 patch057 :=
  Strip.append part051_054 part055_057 (by unfold Patch.touches;decide +kernel) edge054
lemma part044_057 : Strip system tests patch044 patch057 :=
  Strip.append part044_050 part051_057 (by unfold Patch.touches;decide +kernel) edge050
lemma part029_057 : Strip system tests patch029 patch057 :=
  Strip.append part029_043 part044_057 (by unfold Patch.touches;decide +kernel) edge043
lemma part000_057 : Strip system tests patch000 patch057 :=
  Strip.append part000_028 part029_057 (by unfold Patch.touches;decide +kernel) edge028
theorem covered : FamilyOn cfg system tests patch000.left patch057.right := part000_057.family
end PL01.Family.TwoQuery.Slate.Delta

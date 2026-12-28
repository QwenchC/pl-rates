import Papers.CedarGlue
import Papers.CedarGMeet
namespace PL01.Family.TwoQuery.Slate.Gamma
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
lemma part004_006 : Strip system tests patch004 patch006 :=
  Strip.append part004_005 checked006.strip (by unfold Patch.touches;decide +kernel) edge005
lemma part000_006 : Strip system tests patch000 patch006 :=
  Strip.append part000_003 part004_006 (by unfold Patch.touches;decide +kernel) edge003
lemma part007_008 : Strip system tests patch007 patch008 :=
  Strip.append checked007.strip checked008.strip (by unfold Patch.touches;decide +kernel) edge007
lemma part009_010 : Strip system tests patch009 patch010 :=
  Strip.append checked009.strip checked010.strip (by unfold Patch.touches;decide +kernel) edge009
lemma part007_010 : Strip system tests patch007 patch010 :=
  Strip.append part007_008 part009_010 (by unfold Patch.touches;decide +kernel) edge008
lemma part011_012 : Strip system tests patch011 patch012 :=
  Strip.append checked011.strip checked012.strip (by unfold Patch.touches;decide +kernel) edge011
lemma part011_013 : Strip system tests patch011 patch013 :=
  Strip.append part011_012 checked013.strip (by unfold Patch.touches;decide +kernel) edge012
lemma part007_013 : Strip system tests patch007 patch013 :=
  Strip.append part007_010 part011_013 (by unfold Patch.touches;decide +kernel) edge010
lemma part000_013 : Strip system tests patch000 patch013 :=
  Strip.append part000_006 part007_013 (by unfold Patch.touches;decide +kernel) edge006
lemma part014_015 : Strip system tests patch014 patch015 :=
  Strip.append checked014.strip checked015.strip (by unfold Patch.touches;decide +kernel) edge014
lemma part016_017 : Strip system tests patch016 patch017 :=
  Strip.append checked016.strip checked017.strip (by unfold Patch.touches;decide +kernel) edge016
lemma part014_017 : Strip system tests patch014 patch017 :=
  Strip.append part014_015 part016_017 (by unfold Patch.touches;decide +kernel) edge015
lemma part018_019 : Strip system tests patch018 patch019 :=
  Strip.append checked018.strip checked019.strip (by unfold Patch.touches;decide +kernel) edge018
lemma part018_020 : Strip system tests patch018 patch020 :=
  Strip.append part018_019 checked020.strip (by unfold Patch.touches;decide +kernel) edge019
lemma part014_020 : Strip system tests patch014 patch020 :=
  Strip.append part014_017 part018_020 (by unfold Patch.touches;decide +kernel) edge017
lemma part021_022 : Strip system tests patch021 patch022 :=
  Strip.append checked021.strip checked022.strip (by unfold Patch.touches;decide +kernel) edge021
lemma part021_023 : Strip system tests patch021 patch023 :=
  Strip.append part021_022 checked023.strip (by unfold Patch.touches;decide +kernel) edge022
lemma part024_025 : Strip system tests patch024 patch025 :=
  Strip.append checked024.strip checked025.strip (by unfold Patch.touches;decide +kernel) edge024
lemma part024_026 : Strip system tests patch024 patch026 :=
  Strip.append part024_025 checked026.strip (by unfold Patch.touches;decide +kernel) edge025
lemma part021_026 : Strip system tests patch021 patch026 :=
  Strip.append part021_023 part024_026 (by unfold Patch.touches;decide +kernel) edge023
lemma part014_026 : Strip system tests patch014 patch026 :=
  Strip.append part014_020 part021_026 (by unfold Patch.touches;decide +kernel) edge020
lemma part000_026 : Strip system tests patch000 patch026 :=
  Strip.append part000_013 part014_026 (by unfold Patch.touches;decide +kernel) edge013
lemma part027_028 : Strip system tests patch027 patch028 :=
  Strip.append checked027.strip checked028.strip (by unfold Patch.touches;decide +kernel) edge027
lemma part029_030 : Strip system tests patch029 patch030 :=
  Strip.append checked029.strip checked030.strip (by unfold Patch.touches;decide +kernel) edge029
lemma part027_030 : Strip system tests patch027 patch030 :=
  Strip.append part027_028 part029_030 (by unfold Patch.touches;decide +kernel) edge028
lemma part031_032 : Strip system tests patch031 patch032 :=
  Strip.append checked031.strip checked032.strip (by unfold Patch.touches;decide +kernel) edge031
lemma part031_033 : Strip system tests patch031 patch033 :=
  Strip.append part031_032 checked033.strip (by unfold Patch.touches;decide +kernel) edge032
lemma part027_033 : Strip system tests patch027 patch033 :=
  Strip.append part027_030 part031_033 (by unfold Patch.touches;decide +kernel) edge030
lemma part034_035 : Strip system tests patch034 patch035 :=
  Strip.append checked034.strip checked035.strip (by unfold Patch.touches;decide +kernel) edge034
lemma part034_036 : Strip system tests patch034 patch036 :=
  Strip.append part034_035 checked036.strip (by unfold Patch.touches;decide +kernel) edge035
lemma part037_038 : Strip system tests patch037 patch038 :=
  Strip.append checked037.strip checked038.strip (by unfold Patch.touches;decide +kernel) edge037
lemma part037_039 : Strip system tests patch037 patch039 :=
  Strip.append part037_038 checked039.strip (by unfold Patch.touches;decide +kernel) edge038
lemma part034_039 : Strip system tests patch034 patch039 :=
  Strip.append part034_036 part037_039 (by unfold Patch.touches;decide +kernel) edge036
lemma part027_039 : Strip system tests patch027 patch039 :=
  Strip.append part027_033 part034_039 (by unfold Patch.touches;decide +kernel) edge033
lemma part040_041 : Strip system tests patch040 patch041 :=
  Strip.append checked040.strip checked041.strip (by unfold Patch.touches;decide +kernel) edge040
lemma part042_043 : Strip system tests patch042 patch043 :=
  Strip.append checked042.strip checked043.strip (by unfold Patch.touches;decide +kernel) edge042
lemma part040_043 : Strip system tests patch040 patch043 :=
  Strip.append part040_041 part042_043 (by unfold Patch.touches;decide +kernel) edge041
lemma part044_045 : Strip system tests patch044 patch045 :=
  Strip.append checked044.strip checked045.strip (by unfold Patch.touches;decide +kernel) edge044
lemma part044_046 : Strip system tests patch044 patch046 :=
  Strip.append part044_045 checked046.strip (by unfold Patch.touches;decide +kernel) edge045
lemma part040_046 : Strip system tests patch040 patch046 :=
  Strip.append part040_043 part044_046 (by unfold Patch.touches;decide +kernel) edge043
lemma part047_048 : Strip system tests patch047 patch048 :=
  Strip.append checked047.strip checked048.strip (by unfold Patch.touches;decide +kernel) edge047
lemma part047_049 : Strip system tests patch047 patch049 :=
  Strip.append part047_048 checked049.strip (by unfold Patch.touches;decide +kernel) edge048
lemma part050_051 : Strip system tests patch050 patch051 :=
  Strip.append checked050.strip checked051.strip (by unfold Patch.touches;decide +kernel) edge050
lemma part050_052 : Strip system tests patch050 patch052 :=
  Strip.append part050_051 checked052.strip (by unfold Patch.touches;decide +kernel) edge051
lemma part047_052 : Strip system tests patch047 patch052 :=
  Strip.append part047_049 part050_052 (by unfold Patch.touches;decide +kernel) edge049
lemma part040_052 : Strip system tests patch040 patch052 :=
  Strip.append part040_046 part047_052 (by unfold Patch.touches;decide +kernel) edge046
lemma part027_052 : Strip system tests patch027 patch052 :=
  Strip.append part027_039 part040_052 (by unfold Patch.touches;decide +kernel) edge039
lemma part000_052 : Strip system tests patch000 patch052 :=
  Strip.append part000_026 part027_052 (by unfold Patch.touches;decide +kernel) edge026
lemma part053_054 : Strip system tests patch053 patch054 :=
  Strip.append checked053.strip checked054.strip (by unfold Patch.touches;decide +kernel) edge053
lemma part055_056 : Strip system tests patch055 patch056 :=
  Strip.append checked055.strip checked056.strip (by unfold Patch.touches;decide +kernel) edge055
lemma part053_056 : Strip system tests patch053 patch056 :=
  Strip.append part053_054 part055_056 (by unfold Patch.touches;decide +kernel) edge054
lemma part057_058 : Strip system tests patch057 patch058 :=
  Strip.append checked057.strip checked058.strip (by unfold Patch.touches;decide +kernel) edge057
lemma part057_059 : Strip system tests patch057 patch059 :=
  Strip.append part057_058 checked059.strip (by unfold Patch.touches;decide +kernel) edge058
lemma part053_059 : Strip system tests patch053 patch059 :=
  Strip.append part053_056 part057_059 (by unfold Patch.touches;decide +kernel) edge056
lemma part060_061 : Strip system tests patch060 patch061 :=
  Strip.append checked060.strip checked061.strip (by unfold Patch.touches;decide +kernel) edge060
lemma part060_062 : Strip system tests patch060 patch062 :=
  Strip.append part060_061 checked062.strip (by unfold Patch.touches;decide +kernel) edge061
lemma part063_064 : Strip system tests patch063 patch064 :=
  Strip.append checked063.strip checked064.strip (by unfold Patch.touches;decide +kernel) edge063
lemma part063_065 : Strip system tests patch063 patch065 :=
  Strip.append part063_064 checked065.strip (by unfold Patch.touches;decide +kernel) edge064
lemma part060_065 : Strip system tests patch060 patch065 :=
  Strip.append part060_062 part063_065 (by unfold Patch.touches;decide +kernel) edge062
lemma part053_065 : Strip system tests patch053 patch065 :=
  Strip.append part053_059 part060_065 (by unfold Patch.touches;decide +kernel) edge059
lemma part066_067 : Strip system tests patch066 patch067 :=
  Strip.append checked066.strip checked067.strip (by unfold Patch.touches;decide +kernel) edge066
lemma part068_069 : Strip system tests patch068 patch069 :=
  Strip.append checked068.strip checked069.strip (by unfold Patch.touches;decide +kernel) edge068
lemma part066_069 : Strip system tests patch066 patch069 :=
  Strip.append part066_067 part068_069 (by unfold Patch.touches;decide +kernel) edge067
lemma part070_071 : Strip system tests patch070 patch071 :=
  Strip.append checked070.strip checked071.strip (by unfold Patch.touches;decide +kernel) edge070
lemma part070_072 : Strip system tests patch070 patch072 :=
  Strip.append part070_071 checked072.strip (by unfold Patch.touches;decide +kernel) edge071
lemma part066_072 : Strip system tests patch066 patch072 :=
  Strip.append part066_069 part070_072 (by unfold Patch.touches;decide +kernel) edge069
lemma part073_074 : Strip system tests patch073 patch074 :=
  Strip.append checked073.strip checked074.strip (by unfold Patch.touches;decide +kernel) edge073
lemma part073_075 : Strip system tests patch073 patch075 :=
  Strip.append part073_074 checked075.strip (by unfold Patch.touches;decide +kernel) edge074
lemma part076_077 : Strip system tests patch076 patch077 :=
  Strip.append checked076.strip checked077.strip (by unfold Patch.touches;decide +kernel) edge076
lemma part076_078 : Strip system tests patch076 patch078 :=
  Strip.append part076_077 checked078.strip (by unfold Patch.touches;decide +kernel) edge077
lemma part073_078 : Strip system tests patch073 patch078 :=
  Strip.append part073_075 part076_078 (by unfold Patch.touches;decide +kernel) edge075
lemma part066_078 : Strip system tests patch066 patch078 :=
  Strip.append part066_072 part073_078 (by unfold Patch.touches;decide +kernel) edge072
lemma part053_078 : Strip system tests patch053 patch078 :=
  Strip.append part053_065 part066_078 (by unfold Patch.touches;decide +kernel) edge065
lemma part079_080 : Strip system tests patch079 patch080 :=
  Strip.append checked079.strip checked080.strip (by unfold Patch.touches;decide +kernel) edge079
lemma part081_082 : Strip system tests patch081 patch082 :=
  Strip.append checked081.strip checked082.strip (by unfold Patch.touches;decide +kernel) edge081
lemma part079_082 : Strip system tests patch079 patch082 :=
  Strip.append part079_080 part081_082 (by unfold Patch.touches;decide +kernel) edge080
lemma part083_084 : Strip system tests patch083 patch084 :=
  Strip.append checked083.strip checked084.strip (by unfold Patch.touches;decide +kernel) edge083
lemma part083_085 : Strip system tests patch083 patch085 :=
  Strip.append part083_084 checked085.strip (by unfold Patch.touches;decide +kernel) edge084
lemma part079_085 : Strip system tests patch079 patch085 :=
  Strip.append part079_082 part083_085 (by unfold Patch.touches;decide +kernel) edge082
lemma part086_087 : Strip system tests patch086 patch087 :=
  Strip.append checked086.strip checked087.strip (by unfold Patch.touches;decide +kernel) edge086
lemma part086_088 : Strip system tests patch086 patch088 :=
  Strip.append part086_087 checked088.strip (by unfold Patch.touches;decide +kernel) edge087
lemma part089_090 : Strip system tests patch089 patch090 :=
  Strip.append checked089.strip checked090.strip (by unfold Patch.touches;decide +kernel) edge089
lemma part089_091 : Strip system tests patch089 patch091 :=
  Strip.append part089_090 checked091.strip (by unfold Patch.touches;decide +kernel) edge090
lemma part086_091 : Strip system tests patch086 patch091 :=
  Strip.append part086_088 part089_091 (by unfold Patch.touches;decide +kernel) edge088
lemma part079_091 : Strip system tests patch079 patch091 :=
  Strip.append part079_085 part086_091 (by unfold Patch.touches;decide +kernel) edge085
lemma part092_093 : Strip system tests patch092 patch093 :=
  Strip.append checked092.strip checked093.strip (by unfold Patch.touches;decide +kernel) edge092
lemma part094_095 : Strip system tests patch094 patch095 :=
  Strip.append checked094.strip checked095.strip (by unfold Patch.touches;decide +kernel) edge094
lemma part092_095 : Strip system tests patch092 patch095 :=
  Strip.append part092_093 part094_095 (by unfold Patch.touches;decide +kernel) edge093
lemma part096_097 : Strip system tests patch096 patch097 :=
  Strip.append checked096.strip checked097.strip (by unfold Patch.touches;decide +kernel) edge096
lemma part096_098 : Strip system tests patch096 patch098 :=
  Strip.append part096_097 checked098.strip (by unfold Patch.touches;decide +kernel) edge097
lemma part092_098 : Strip system tests patch092 patch098 :=
  Strip.append part092_095 part096_098 (by unfold Patch.touches;decide +kernel) edge095
lemma part099_100 : Strip system tests patch099 patch100 :=
  Strip.append checked099.strip checked100.strip (by unfold Patch.touches;decide +kernel) edge099
lemma part099_101 : Strip system tests patch099 patch101 :=
  Strip.append part099_100 checked101.strip (by unfold Patch.touches;decide +kernel) edge100
lemma part102_103 : Strip system tests patch102 patch103 :=
  Strip.append checked102.strip checked103.strip (by unfold Patch.touches;decide +kernel) edge102
lemma part102_104 : Strip system tests patch102 patch104 :=
  Strip.append part102_103 checked104.strip (by unfold Patch.touches;decide +kernel) edge103
lemma part099_104 : Strip system tests patch099 patch104 :=
  Strip.append part099_101 part102_104 (by unfold Patch.touches;decide +kernel) edge101
lemma part092_104 : Strip system tests patch092 patch104 :=
  Strip.append part092_098 part099_104 (by unfold Patch.touches;decide +kernel) edge098
lemma part079_104 : Strip system tests patch079 patch104 :=
  Strip.append part079_091 part092_104 (by unfold Patch.touches;decide +kernel) edge091
lemma part053_104 : Strip system tests patch053 patch104 :=
  Strip.append part053_078 part079_104 (by unfold Patch.touches;decide +kernel) edge078
lemma part000_104 : Strip system tests patch000 patch104 :=
  Strip.append part000_052 part053_104 (by unfold Patch.touches;decide +kernel) edge052
theorem covered : FamilyOn cfg system tests patch000.left patch104.right := part000_104.family
end PL01.Family.TwoQuery.Slate.Gamma

import Papers.ZephyrAPack000
import Papers.ZephyrAPack001
import Papers.ZephyrAPack002
import Papers.ZephyrAPack003
import Papers.ZephyrAPack004
import Papers.ZephyrAPack005
import Papers.ZephyrAPack006
import Papers.ZephyrAPack007
import Papers.ZephyrAPack008
import Papers.ZephyrAPack009
import Papers.ZephyrAPack010
import Papers.ZephyrAPack011
import Papers.ZephyrAPack012
import Papers.ZephyrAPack013
import Papers.ZephyrAPack014
import Papers.ZephyrAPack015
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
lemma group000_001 : Plane.Sweep system tests (Passed indicator .neg system tests) patch000 patch001 :=
  Plane.Sweep.join cell000 cell001 (by unfold Patch.touches;decide +kernel) edge000
lemma group000_002 : Plane.Sweep system tests (Passed indicator .neg system tests) patch000 patch002 :=
  Plane.Sweep.join group000_001 cell002 (by unfold Patch.touches;decide +kernel) edge001
lemma group003_004 : Plane.Sweep system tests (Passed indicator .neg system tests) patch003 patch004 :=
  Plane.Sweep.join cell003 cell004 (by unfold Patch.touches;decide +kernel) edge003
lemma group000_004 : Plane.Sweep system tests (Passed indicator .neg system tests) patch000 patch004 :=
  Plane.Sweep.join group000_002 group003_004 (by unfold Patch.touches;decide +kernel) edge002
lemma group005_006 : Plane.Sweep system tests (Passed indicator .neg system tests) patch005 patch006 :=
  Plane.Sweep.join cell005 cell006 (by unfold Patch.touches;decide +kernel) edge005
lemma group005_007 : Plane.Sweep system tests (Passed indicator .neg system tests) patch005 patch007 :=
  Plane.Sweep.join group005_006 cell007 (by unfold Patch.touches;decide +kernel) edge006
lemma group008_009 : Plane.Sweep system tests (Passed indicator .neg system tests) patch008 patch009 :=
  Plane.Sweep.join cell008 cell009 (by unfold Patch.touches;decide +kernel) edge008
lemma group005_009 : Plane.Sweep system tests (Passed indicator .neg system tests) patch005 patch009 :=
  Plane.Sweep.join group005_007 group008_009 (by unfold Patch.touches;decide +kernel) edge007
lemma group000_009 : Plane.Sweep system tests (Passed indicator .neg system tests) patch000 patch009 :=
  Plane.Sweep.join group000_004 group005_009 (by unfold Patch.touches;decide +kernel) edge004
lemma group010_011 : Plane.Sweep system tests (Passed indicator .neg system tests) patch010 patch011 :=
  Plane.Sweep.join cell010 cell011 (by unfold Patch.touches;decide +kernel) edge010
lemma group010_012 : Plane.Sweep system tests (Passed indicator .neg system tests) patch010 patch012 :=
  Plane.Sweep.join group010_011 cell012 (by unfold Patch.touches;decide +kernel) edge011
lemma group013_014 : Plane.Sweep system tests (Passed indicator .neg system tests) patch013 patch014 :=
  Plane.Sweep.join cell013 cell014 (by unfold Patch.touches;decide +kernel) edge013
lemma group010_014 : Plane.Sweep system tests (Passed indicator .neg system tests) patch010 patch014 :=
  Plane.Sweep.join group010_012 group013_014 (by unfold Patch.touches;decide +kernel) edge012
lemma group015_016 : Plane.Sweep system tests (Passed indicator .neg system tests) patch015 patch016 :=
  Plane.Sweep.join cell015 cell016 (by unfold Patch.touches;decide +kernel) edge015
lemma group015_017 : Plane.Sweep system tests (Passed indicator .neg system tests) patch015 patch017 :=
  Plane.Sweep.join group015_016 cell017 (by unfold Patch.touches;decide +kernel) edge016
lemma group018_019 : Plane.Sweep system tests (Passed indicator .neg system tests) patch018 patch019 :=
  Plane.Sweep.join cell018 cell019 (by unfold Patch.touches;decide +kernel) edge018
lemma group015_019 : Plane.Sweep system tests (Passed indicator .neg system tests) patch015 patch019 :=
  Plane.Sweep.join group015_017 group018_019 (by unfold Patch.touches;decide +kernel) edge017
lemma group010_019 : Plane.Sweep system tests (Passed indicator .neg system tests) patch010 patch019 :=
  Plane.Sweep.join group010_014 group015_019 (by unfold Patch.touches;decide +kernel) edge014
lemma group000_019 : Plane.Sweep system tests (Passed indicator .neg system tests) patch000 patch019 :=
  Plane.Sweep.join group000_009 group010_019 (by unfold Patch.touches;decide +kernel) edge009
lemma group020_021 : Plane.Sweep system tests (Passed indicator .neg system tests) patch020 patch021 :=
  Plane.Sweep.join cell020 cell021 (by unfold Patch.touches;decide +kernel) edge020
lemma group020_022 : Plane.Sweep system tests (Passed indicator .neg system tests) patch020 patch022 :=
  Plane.Sweep.join group020_021 cell022 (by unfold Patch.touches;decide +kernel) edge021
lemma group023_024 : Plane.Sweep system tests (Passed indicator .neg system tests) patch023 patch024 :=
  Plane.Sweep.join cell023 cell024 (by unfold Patch.touches;decide +kernel) edge023
lemma group020_024 : Plane.Sweep system tests (Passed indicator .neg system tests) patch020 patch024 :=
  Plane.Sweep.join group020_022 group023_024 (by unfold Patch.touches;decide +kernel) edge022
lemma group025_026 : Plane.Sweep system tests (Passed indicator .neg system tests) patch025 patch026 :=
  Plane.Sweep.join cell025 cell026 (by unfold Patch.touches;decide +kernel) edge025
lemma group025_027 : Plane.Sweep system tests (Passed indicator .neg system tests) patch025 patch027 :=
  Plane.Sweep.join group025_026 cell027 (by unfold Patch.touches;decide +kernel) edge026
lemma group028_029 : Plane.Sweep system tests (Passed indicator .neg system tests) patch028 patch029 :=
  Plane.Sweep.join cell028 cell029 (by unfold Patch.touches;decide +kernel) edge028
lemma group025_029 : Plane.Sweep system tests (Passed indicator .neg system tests) patch025 patch029 :=
  Plane.Sweep.join group025_027 group028_029 (by unfold Patch.touches;decide +kernel) edge027
lemma group020_029 : Plane.Sweep system tests (Passed indicator .neg system tests) patch020 patch029 :=
  Plane.Sweep.join group020_024 group025_029 (by unfold Patch.touches;decide +kernel) edge024
lemma group030_031 : Plane.Sweep system tests (Passed indicator .neg system tests) patch030 patch031 :=
  Plane.Sweep.join cell030 cell031 (by unfold Patch.touches;decide +kernel) edge030
lemma group030_032 : Plane.Sweep system tests (Passed indicator .neg system tests) patch030 patch032 :=
  Plane.Sweep.join group030_031 cell032 (by unfold Patch.touches;decide +kernel) edge031
lemma group033_034 : Plane.Sweep system tests (Passed indicator .neg system tests) patch033 patch034 :=
  Plane.Sweep.join cell033 cell034 (by unfold Patch.touches;decide +kernel) edge033
lemma group030_034 : Plane.Sweep system tests (Passed indicator .neg system tests) patch030 patch034 :=
  Plane.Sweep.join group030_032 group033_034 (by unfold Patch.touches;decide +kernel) edge032
lemma group035_036 : Plane.Sweep system tests (Passed indicator .neg system tests) patch035 patch036 :=
  Plane.Sweep.join cell035 cell036 (by unfold Patch.touches;decide +kernel) edge035
lemma group035_037 : Plane.Sweep system tests (Passed indicator .neg system tests) patch035 patch037 :=
  Plane.Sweep.join group035_036 cell037 (by unfold Patch.touches;decide +kernel) edge036
lemma group038_039 : Plane.Sweep system tests (Passed indicator .neg system tests) patch038 patch039 :=
  Plane.Sweep.join cell038 cell039 (by unfold Patch.touches;decide +kernel) edge038
lemma group035_039 : Plane.Sweep system tests (Passed indicator .neg system tests) patch035 patch039 :=
  Plane.Sweep.join group035_037 group038_039 (by unfold Patch.touches;decide +kernel) edge037
lemma group030_039 : Plane.Sweep system tests (Passed indicator .neg system tests) patch030 patch039 :=
  Plane.Sweep.join group030_034 group035_039 (by unfold Patch.touches;decide +kernel) edge034
lemma group020_039 : Plane.Sweep system tests (Passed indicator .neg system tests) patch020 patch039 :=
  Plane.Sweep.join group020_029 group030_039 (by unfold Patch.touches;decide +kernel) edge029
lemma group000_039 : Plane.Sweep system tests (Passed indicator .neg system tests) patch000 patch039 :=
  Plane.Sweep.join group000_019 group020_039 (by unfold Patch.touches;decide +kernel) edge019
lemma group040_041 : Plane.Sweep system tests (Passed indicator .neg system tests) patch040 patch041 :=
  Plane.Sweep.join cell040 cell041 (by unfold Patch.touches;decide +kernel) edge040
lemma group040_042 : Plane.Sweep system tests (Passed indicator .neg system tests) patch040 patch042 :=
  Plane.Sweep.join group040_041 cell042 (by unfold Patch.touches;decide +kernel) edge041
lemma group043_044 : Plane.Sweep system tests (Passed indicator .neg system tests) patch043 patch044 :=
  Plane.Sweep.join cell043 cell044 (by unfold Patch.touches;decide +kernel) edge043
lemma group040_044 : Plane.Sweep system tests (Passed indicator .neg system tests) patch040 patch044 :=
  Plane.Sweep.join group040_042 group043_044 (by unfold Patch.touches;decide +kernel) edge042
lemma group045_046 : Plane.Sweep system tests (Passed indicator .neg system tests) patch045 patch046 :=
  Plane.Sweep.join cell045 cell046 (by unfold Patch.touches;decide +kernel) edge045
lemma group045_047 : Plane.Sweep system tests (Passed indicator .neg system tests) patch045 patch047 :=
  Plane.Sweep.join group045_046 cell047 (by unfold Patch.touches;decide +kernel) edge046
lemma group048_049 : Plane.Sweep system tests (Passed indicator .neg system tests) patch048 patch049 :=
  Plane.Sweep.join cell048 cell049 (by unfold Patch.touches;decide +kernel) edge048
lemma group045_049 : Plane.Sweep system tests (Passed indicator .neg system tests) patch045 patch049 :=
  Plane.Sweep.join group045_047 group048_049 (by unfold Patch.touches;decide +kernel) edge047
lemma group040_049 : Plane.Sweep system tests (Passed indicator .neg system tests) patch040 patch049 :=
  Plane.Sweep.join group040_044 group045_049 (by unfold Patch.touches;decide +kernel) edge044
lemma group050_051 : Plane.Sweep system tests (Passed indicator .neg system tests) patch050 patch051 :=
  Plane.Sweep.join cell050 cell051 (by unfold Patch.touches;decide +kernel) edge050
lemma group050_052 : Plane.Sweep system tests (Passed indicator .neg system tests) patch050 patch052 :=
  Plane.Sweep.join group050_051 cell052 (by unfold Patch.touches;decide +kernel) edge051
lemma group053_054 : Plane.Sweep system tests (Passed indicator .neg system tests) patch053 patch054 :=
  Plane.Sweep.join cell053 cell054 (by unfold Patch.touches;decide +kernel) edge053
lemma group050_054 : Plane.Sweep system tests (Passed indicator .neg system tests) patch050 patch054 :=
  Plane.Sweep.join group050_052 group053_054 (by unfold Patch.touches;decide +kernel) edge052
lemma group055_056 : Plane.Sweep system tests (Passed indicator .neg system tests) patch055 patch056 :=
  Plane.Sweep.join cell055 cell056 (by unfold Patch.touches;decide +kernel) edge055
lemma group055_057 : Plane.Sweep system tests (Passed indicator .neg system tests) patch055 patch057 :=
  Plane.Sweep.join group055_056 cell057 (by unfold Patch.touches;decide +kernel) edge056
lemma group058_059 : Plane.Sweep system tests (Passed indicator .neg system tests) patch058 patch059 :=
  Plane.Sweep.join cell058 cell059 (by unfold Patch.touches;decide +kernel) edge058
lemma group055_059 : Plane.Sweep system tests (Passed indicator .neg system tests) patch055 patch059 :=
  Plane.Sweep.join group055_057 group058_059 (by unfold Patch.touches;decide +kernel) edge057
lemma group050_059 : Plane.Sweep system tests (Passed indicator .neg system tests) patch050 patch059 :=
  Plane.Sweep.join group050_054 group055_059 (by unfold Patch.touches;decide +kernel) edge054
lemma group040_059 : Plane.Sweep system tests (Passed indicator .neg system tests) patch040 patch059 :=
  Plane.Sweep.join group040_049 group050_059 (by unfold Patch.touches;decide +kernel) edge049
lemma group060_061 : Plane.Sweep system tests (Passed indicator .neg system tests) patch060 patch061 :=
  Plane.Sweep.join cell060 cell061 (by unfold Patch.touches;decide +kernel) edge060
lemma group060_062 : Plane.Sweep system tests (Passed indicator .neg system tests) patch060 patch062 :=
  Plane.Sweep.join group060_061 cell062 (by unfold Patch.touches;decide +kernel) edge061
lemma group063_064 : Plane.Sweep system tests (Passed indicator .neg system tests) patch063 patch064 :=
  Plane.Sweep.join cell063 cell064 (by unfold Patch.touches;decide +kernel) edge063
lemma group060_064 : Plane.Sweep system tests (Passed indicator .neg system tests) patch060 patch064 :=
  Plane.Sweep.join group060_062 group063_064 (by unfold Patch.touches;decide +kernel) edge062
lemma group065_066 : Plane.Sweep system tests (Passed indicator .neg system tests) patch065 patch066 :=
  Plane.Sweep.join cell065 cell066 (by unfold Patch.touches;decide +kernel) edge065
lemma group065_067 : Plane.Sweep system tests (Passed indicator .neg system tests) patch065 patch067 :=
  Plane.Sweep.join group065_066 cell067 (by unfold Patch.touches;decide +kernel) edge066
lemma group068_069 : Plane.Sweep system tests (Passed indicator .neg system tests) patch068 patch069 :=
  Plane.Sweep.join cell068 cell069 (by unfold Patch.touches;decide +kernel) edge068
lemma group065_069 : Plane.Sweep system tests (Passed indicator .neg system tests) patch065 patch069 :=
  Plane.Sweep.join group065_067 group068_069 (by unfold Patch.touches;decide +kernel) edge067
lemma group060_069 : Plane.Sweep system tests (Passed indicator .neg system tests) patch060 patch069 :=
  Plane.Sweep.join group060_064 group065_069 (by unfold Patch.touches;decide +kernel) edge064
lemma group070_071 : Plane.Sweep system tests (Passed indicator .neg system tests) patch070 patch071 :=
  Plane.Sweep.join cell070 cell071 (by unfold Patch.touches;decide +kernel) edge070
lemma group070_072 : Plane.Sweep system tests (Passed indicator .neg system tests) patch070 patch072 :=
  Plane.Sweep.join group070_071 cell072 (by unfold Patch.touches;decide +kernel) edge071
lemma group073_074 : Plane.Sweep system tests (Passed indicator .neg system tests) patch073 patch074 :=
  Plane.Sweep.join cell073 cell074 (by unfold Patch.touches;decide +kernel) edge073
lemma group070_074 : Plane.Sweep system tests (Passed indicator .neg system tests) patch070 patch074 :=
  Plane.Sweep.join group070_072 group073_074 (by unfold Patch.touches;decide +kernel) edge072
lemma group075_076 : Plane.Sweep system tests (Passed indicator .neg system tests) patch075 patch076 :=
  Plane.Sweep.join cell075 cell076 (by unfold Patch.touches;decide +kernel) edge075
lemma group075_077 : Plane.Sweep system tests (Passed indicator .neg system tests) patch075 patch077 :=
  Plane.Sweep.join group075_076 cell077 (by unfold Patch.touches;decide +kernel) edge076
lemma group078_079 : Plane.Sweep system tests (Passed indicator .neg system tests) patch078 patch079 :=
  Plane.Sweep.join cell078 cell079 (by unfold Patch.touches;decide +kernel) edge078
lemma group075_079 : Plane.Sweep system tests (Passed indicator .neg system tests) patch075 patch079 :=
  Plane.Sweep.join group075_077 group078_079 (by unfold Patch.touches;decide +kernel) edge077
lemma group070_079 : Plane.Sweep system tests (Passed indicator .neg system tests) patch070 patch079 :=
  Plane.Sweep.join group070_074 group075_079 (by unfold Patch.touches;decide +kernel) edge074
lemma group060_079 : Plane.Sweep system tests (Passed indicator .neg system tests) patch060 patch079 :=
  Plane.Sweep.join group060_069 group070_079 (by unfold Patch.touches;decide +kernel) edge069
lemma group040_079 : Plane.Sweep system tests (Passed indicator .neg system tests) patch040 patch079 :=
  Plane.Sweep.join group040_059 group060_079 (by unfold Patch.touches;decide +kernel) edge059
lemma group000_079 : Plane.Sweep system tests (Passed indicator .neg system tests) patch000 patch079 :=
  Plane.Sweep.join group000_039 group040_079 (by unfold Patch.touches;decide +kernel) edge039
lemma group080_081 : Plane.Sweep system tests (Passed indicator .neg system tests) patch080 patch081 :=
  Plane.Sweep.join cell080 cell081 (by unfold Patch.touches;decide +kernel) edge080
lemma group080_082 : Plane.Sweep system tests (Passed indicator .neg system tests) patch080 patch082 :=
  Plane.Sweep.join group080_081 cell082 (by unfold Patch.touches;decide +kernel) edge081
lemma group083_084 : Plane.Sweep system tests (Passed indicator .neg system tests) patch083 patch084 :=
  Plane.Sweep.join cell083 cell084 (by unfold Patch.touches;decide +kernel) edge083
lemma group080_084 : Plane.Sweep system tests (Passed indicator .neg system tests) patch080 patch084 :=
  Plane.Sweep.join group080_082 group083_084 (by unfold Patch.touches;decide +kernel) edge082
lemma group085_086 : Plane.Sweep system tests (Passed indicator .neg system tests) patch085 patch086 :=
  Plane.Sweep.join cell085 cell086 (by unfold Patch.touches;decide +kernel) edge085
lemma group085_087 : Plane.Sweep system tests (Passed indicator .neg system tests) patch085 patch087 :=
  Plane.Sweep.join group085_086 cell087 (by unfold Patch.touches;decide +kernel) edge086
lemma group088_089 : Plane.Sweep system tests (Passed indicator .neg system tests) patch088 patch089 :=
  Plane.Sweep.join cell088 cell089 (by unfold Patch.touches;decide +kernel) edge088
lemma group085_089 : Plane.Sweep system tests (Passed indicator .neg system tests) patch085 patch089 :=
  Plane.Sweep.join group085_087 group088_089 (by unfold Patch.touches;decide +kernel) edge087
lemma group080_089 : Plane.Sweep system tests (Passed indicator .neg system tests) patch080 patch089 :=
  Plane.Sweep.join group080_084 group085_089 (by unfold Patch.touches;decide +kernel) edge084
lemma group090_091 : Plane.Sweep system tests (Passed indicator .neg system tests) patch090 patch091 :=
  Plane.Sweep.join cell090 cell091 (by unfold Patch.touches;decide +kernel) edge090
lemma group090_092 : Plane.Sweep system tests (Passed indicator .neg system tests) patch090 patch092 :=
  Plane.Sweep.join group090_091 cell092 (by unfold Patch.touches;decide +kernel) edge091
lemma group093_094 : Plane.Sweep system tests (Passed indicator .neg system tests) patch093 patch094 :=
  Plane.Sweep.join cell093 cell094 (by unfold Patch.touches;decide +kernel) edge093
lemma group090_094 : Plane.Sweep system tests (Passed indicator .neg system tests) patch090 patch094 :=
  Plane.Sweep.join group090_092 group093_094 (by unfold Patch.touches;decide +kernel) edge092
lemma group095_096 : Plane.Sweep system tests (Passed indicator .neg system tests) patch095 patch096 :=
  Plane.Sweep.join cell095 cell096 (by unfold Patch.touches;decide +kernel) edge095
lemma group095_097 : Plane.Sweep system tests (Passed indicator .neg system tests) patch095 patch097 :=
  Plane.Sweep.join group095_096 cell097 (by unfold Patch.touches;decide +kernel) edge096
lemma group098_099 : Plane.Sweep system tests (Passed indicator .neg system tests) patch098 patch099 :=
  Plane.Sweep.join cell098 cell099 (by unfold Patch.touches;decide +kernel) edge098
lemma group095_099 : Plane.Sweep system tests (Passed indicator .neg system tests) patch095 patch099 :=
  Plane.Sweep.join group095_097 group098_099 (by unfold Patch.touches;decide +kernel) edge097
lemma group090_099 : Plane.Sweep system tests (Passed indicator .neg system tests) patch090 patch099 :=
  Plane.Sweep.join group090_094 group095_099 (by unfold Patch.touches;decide +kernel) edge094
lemma group080_099 : Plane.Sweep system tests (Passed indicator .neg system tests) patch080 patch099 :=
  Plane.Sweep.join group080_089 group090_099 (by unfold Patch.touches;decide +kernel) edge089
lemma group100_101 : Plane.Sweep system tests (Passed indicator .neg system tests) patch100 patch101 :=
  Plane.Sweep.join cell100 cell101 (by unfold Patch.touches;decide +kernel) edge100
lemma group100_102 : Plane.Sweep system tests (Passed indicator .neg system tests) patch100 patch102 :=
  Plane.Sweep.join group100_101 cell102 (by unfold Patch.touches;decide +kernel) edge101
lemma group103_104 : Plane.Sweep system tests (Passed indicator .neg system tests) patch103 patch104 :=
  Plane.Sweep.join cell103 cell104 (by unfold Patch.touches;decide +kernel) edge103
lemma group100_104 : Plane.Sweep system tests (Passed indicator .neg system tests) patch100 patch104 :=
  Plane.Sweep.join group100_102 group103_104 (by unfold Patch.touches;decide +kernel) edge102
lemma group105_106 : Plane.Sweep system tests (Passed indicator .neg system tests) patch105 patch106 :=
  Plane.Sweep.join cell105 cell106 (by unfold Patch.touches;decide +kernel) edge105
lemma group105_107 : Plane.Sweep system tests (Passed indicator .neg system tests) patch105 patch107 :=
  Plane.Sweep.join group105_106 cell107 (by unfold Patch.touches;decide +kernel) edge106
lemma group108_109 : Plane.Sweep system tests (Passed indicator .neg system tests) patch108 patch109 :=
  Plane.Sweep.join cell108 cell109 (by unfold Patch.touches;decide +kernel) edge108
lemma group105_109 : Plane.Sweep system tests (Passed indicator .neg system tests) patch105 patch109 :=
  Plane.Sweep.join group105_107 group108_109 (by unfold Patch.touches;decide +kernel) edge107
lemma group100_109 : Plane.Sweep system tests (Passed indicator .neg system tests) patch100 patch109 :=
  Plane.Sweep.join group100_104 group105_109 (by unfold Patch.touches;decide +kernel) edge104
lemma group110_111 : Plane.Sweep system tests (Passed indicator .neg system tests) patch110 patch111 :=
  Plane.Sweep.join cell110 cell111 (by unfold Patch.touches;decide +kernel) edge110
lemma group110_112 : Plane.Sweep system tests (Passed indicator .neg system tests) patch110 patch112 :=
  Plane.Sweep.join group110_111 cell112 (by unfold Patch.touches;decide +kernel) edge111
lemma group113_114 : Plane.Sweep system tests (Passed indicator .neg system tests) patch113 patch114 :=
  Plane.Sweep.join cell113 cell114 (by unfold Patch.touches;decide +kernel) edge113
lemma group110_114 : Plane.Sweep system tests (Passed indicator .neg system tests) patch110 patch114 :=
  Plane.Sweep.join group110_112 group113_114 (by unfold Patch.touches;decide +kernel) edge112
lemma group115_116 : Plane.Sweep system tests (Passed indicator .neg system tests) patch115 patch116 :=
  Plane.Sweep.join cell115 cell116 (by unfold Patch.touches;decide +kernel) edge115
lemma group115_117 : Plane.Sweep system tests (Passed indicator .neg system tests) patch115 patch117 :=
  Plane.Sweep.join group115_116 cell117 (by unfold Patch.touches;decide +kernel) edge116
lemma group118_119 : Plane.Sweep system tests (Passed indicator .neg system tests) patch118 patch119 :=
  Plane.Sweep.join cell118 cell119 (by unfold Patch.touches;decide +kernel) edge118
lemma group115_119 : Plane.Sweep system tests (Passed indicator .neg system tests) patch115 patch119 :=
  Plane.Sweep.join group115_117 group118_119 (by unfold Patch.touches;decide +kernel) edge117
lemma group110_119 : Plane.Sweep system tests (Passed indicator .neg system tests) patch110 patch119 :=
  Plane.Sweep.join group110_114 group115_119 (by unfold Patch.touches;decide +kernel) edge114
lemma group100_119 : Plane.Sweep system tests (Passed indicator .neg system tests) patch100 patch119 :=
  Plane.Sweep.join group100_109 group110_119 (by unfold Patch.touches;decide +kernel) edge109
lemma group080_119 : Plane.Sweep system tests (Passed indicator .neg system tests) patch080 patch119 :=
  Plane.Sweep.join group080_099 group100_119 (by unfold Patch.touches;decide +kernel) edge099
lemma group120_121 : Plane.Sweep system tests (Passed indicator .neg system tests) patch120 patch121 :=
  Plane.Sweep.join cell120 cell121 (by unfold Patch.touches;decide +kernel) edge120
lemma group120_122 : Plane.Sweep system tests (Passed indicator .neg system tests) patch120 patch122 :=
  Plane.Sweep.join group120_121 cell122 (by unfold Patch.touches;decide +kernel) edge121
lemma group123_124 : Plane.Sweep system tests (Passed indicator .neg system tests) patch123 patch124 :=
  Plane.Sweep.join cell123 cell124 (by unfold Patch.touches;decide +kernel) edge123
lemma group120_124 : Plane.Sweep system tests (Passed indicator .neg system tests) patch120 patch124 :=
  Plane.Sweep.join group120_122 group123_124 (by unfold Patch.touches;decide +kernel) edge122
lemma group125_126 : Plane.Sweep system tests (Passed indicator .neg system tests) patch125 patch126 :=
  Plane.Sweep.join cell125 cell126 (by unfold Patch.touches;decide +kernel) edge125
lemma group125_127 : Plane.Sweep system tests (Passed indicator .neg system tests) patch125 patch127 :=
  Plane.Sweep.join group125_126 cell127 (by unfold Patch.touches;decide +kernel) edge126
lemma group128_129 : Plane.Sweep system tests (Passed indicator .neg system tests) patch128 patch129 :=
  Plane.Sweep.join cell128 cell129 (by unfold Patch.touches;decide +kernel) edge128
lemma group125_129 : Plane.Sweep system tests (Passed indicator .neg system tests) patch125 patch129 :=
  Plane.Sweep.join group125_127 group128_129 (by unfold Patch.touches;decide +kernel) edge127
lemma group120_129 : Plane.Sweep system tests (Passed indicator .neg system tests) patch120 patch129 :=
  Plane.Sweep.join group120_124 group125_129 (by unfold Patch.touches;decide +kernel) edge124
lemma group130_131 : Plane.Sweep system tests (Passed indicator .neg system tests) patch130 patch131 :=
  Plane.Sweep.join cell130 cell131 (by unfold Patch.touches;decide +kernel) edge130
lemma group130_132 : Plane.Sweep system tests (Passed indicator .neg system tests) patch130 patch132 :=
  Plane.Sweep.join group130_131 cell132 (by unfold Patch.touches;decide +kernel) edge131
lemma group133_134 : Plane.Sweep system tests (Passed indicator .neg system tests) patch133 patch134 :=
  Plane.Sweep.join cell133 cell134 (by unfold Patch.touches;decide +kernel) edge133
lemma group130_134 : Plane.Sweep system tests (Passed indicator .neg system tests) patch130 patch134 :=
  Plane.Sweep.join group130_132 group133_134 (by unfold Patch.touches;decide +kernel) edge132
lemma group135_136 : Plane.Sweep system tests (Passed indicator .neg system tests) patch135 patch136 :=
  Plane.Sweep.join cell135 cell136 (by unfold Patch.touches;decide +kernel) edge135
lemma group135_137 : Plane.Sweep system tests (Passed indicator .neg system tests) patch135 patch137 :=
  Plane.Sweep.join group135_136 cell137 (by unfold Patch.touches;decide +kernel) edge136
lemma group138_139 : Plane.Sweep system tests (Passed indicator .neg system tests) patch138 patch139 :=
  Plane.Sweep.join cell138 cell139 (by unfold Patch.touches;decide +kernel) edge138
lemma group135_139 : Plane.Sweep system tests (Passed indicator .neg system tests) patch135 patch139 :=
  Plane.Sweep.join group135_137 group138_139 (by unfold Patch.touches;decide +kernel) edge137
lemma group130_139 : Plane.Sweep system tests (Passed indicator .neg system tests) patch130 patch139 :=
  Plane.Sweep.join group130_134 group135_139 (by unfold Patch.touches;decide +kernel) edge134
lemma group120_139 : Plane.Sweep system tests (Passed indicator .neg system tests) patch120 patch139 :=
  Plane.Sweep.join group120_129 group130_139 (by unfold Patch.touches;decide +kernel) edge129
lemma group140_141 : Plane.Sweep system tests (Passed indicator .neg system tests) patch140 patch141 :=
  Plane.Sweep.join cell140 cell141 (by unfold Patch.touches;decide +kernel) edge140
lemma group140_142 : Plane.Sweep system tests (Passed indicator .neg system tests) patch140 patch142 :=
  Plane.Sweep.join group140_141 cell142 (by unfold Patch.touches;decide +kernel) edge141
lemma group143_144 : Plane.Sweep system tests (Passed indicator .neg system tests) patch143 patch144 :=
  Plane.Sweep.join cell143 cell144 (by unfold Patch.touches;decide +kernel) edge143
lemma group140_144 : Plane.Sweep system tests (Passed indicator .neg system tests) patch140 patch144 :=
  Plane.Sweep.join group140_142 group143_144 (by unfold Patch.touches;decide +kernel) edge142
lemma group145_146 : Plane.Sweep system tests (Passed indicator .neg system tests) patch145 patch146 :=
  Plane.Sweep.join cell145 cell146 (by unfold Patch.touches;decide +kernel) edge145
lemma group145_147 : Plane.Sweep system tests (Passed indicator .neg system tests) patch145 patch147 :=
  Plane.Sweep.join group145_146 cell147 (by unfold Patch.touches;decide +kernel) edge146
lemma group148_149 : Plane.Sweep system tests (Passed indicator .neg system tests) patch148 patch149 :=
  Plane.Sweep.join cell148 cell149 (by unfold Patch.touches;decide +kernel) edge148
lemma group145_149 : Plane.Sweep system tests (Passed indicator .neg system tests) patch145 patch149 :=
  Plane.Sweep.join group145_147 group148_149 (by unfold Patch.touches;decide +kernel) edge147
lemma group140_149 : Plane.Sweep system tests (Passed indicator .neg system tests) patch140 patch149 :=
  Plane.Sweep.join group140_144 group145_149 (by unfold Patch.touches;decide +kernel) edge144
lemma group150_151 : Plane.Sweep system tests (Passed indicator .neg system tests) patch150 patch151 :=
  Plane.Sweep.join cell150 cell151 (by unfold Patch.touches;decide +kernel) edge150
lemma group150_152 : Plane.Sweep system tests (Passed indicator .neg system tests) patch150 patch152 :=
  Plane.Sweep.join group150_151 cell152 (by unfold Patch.touches;decide +kernel) edge151
lemma group153_154 : Plane.Sweep system tests (Passed indicator .neg system tests) patch153 patch154 :=
  Plane.Sweep.join cell153 cell154 (by unfold Patch.touches;decide +kernel) edge153
lemma group150_154 : Plane.Sweep system tests (Passed indicator .neg system tests) patch150 patch154 :=
  Plane.Sweep.join group150_152 group153_154 (by unfold Patch.touches;decide +kernel) edge152
lemma group155_156 : Plane.Sweep system tests (Passed indicator .neg system tests) patch155 patch156 :=
  Plane.Sweep.join cell155 cell156 (by unfold Patch.touches;decide +kernel) edge155
lemma group157_158 : Plane.Sweep system tests (Passed indicator .neg system tests) patch157 patch158 :=
  Plane.Sweep.join cell157 cell158 (by unfold Patch.touches;decide +kernel) edge157
lemma group155_158 : Plane.Sweep system tests (Passed indicator .neg system tests) patch155 patch158 :=
  Plane.Sweep.join group155_156 group157_158 (by unfold Patch.touches;decide +kernel) edge156
lemma group150_158 : Plane.Sweep system tests (Passed indicator .neg system tests) patch150 patch158 :=
  Plane.Sweep.join group150_154 group155_158 (by unfold Patch.touches;decide +kernel) edge154
lemma group140_158 : Plane.Sweep system tests (Passed indicator .neg system tests) patch140 patch158 :=
  Plane.Sweep.join group140_149 group150_158 (by unfold Patch.touches;decide +kernel) edge149
lemma group120_158 : Plane.Sweep system tests (Passed indicator .neg system tests) patch120 patch158 :=
  Plane.Sweep.join group120_139 group140_158 (by unfold Patch.touches;decide +kernel) edge139
lemma group080_158 : Plane.Sweep system tests (Passed indicator .neg system tests) patch080 patch158 :=
  Plane.Sweep.join group080_119 group120_158 (by unfold Patch.touches;decide +kernel) edge119
lemma group000_158 : Plane.Sweep system tests (Passed indicator .neg system tests) patch000 patch158 :=
  Plane.Sweep.join group000_079 group080_158 (by unfold Patch.touches;decide +kernel) edge079
theorem all {s : ℝ} (hs : s∈Set.Icc (6387/16384:ℝ) (16384/16384)) :
    DifferentiableAt ℝ (evaluate path indicator) s ∧ Test.fact (evaluate path indicator) s .neg := by
  have h := regular hs
  rw [← first,← last] at hs
  exact group000_158.transfer part000_158 hs path h rfl
end PL01.Family.TwoQuery.Slate.Profit.Alpha

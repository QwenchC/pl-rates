import Papers.CedarGlue
import Papers.CedarAMeet
namespace PL01.Family.TwoQuery.Slate.Alpha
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
lemma part005_007 : Strip system tests patch005 patch007 :=
  Strip.append part005_006 checked007.strip (by unfold Patch.touches;decide +kernel) edge006
lemma part008_009 : Strip system tests patch008 patch009 :=
  Strip.append checked008.strip checked009.strip (by unfold Patch.touches;decide +kernel) edge008
lemma part005_009 : Strip system tests patch005 patch009 :=
  Strip.append part005_007 part008_009 (by unfold Patch.touches;decide +kernel) edge007
lemma part000_009 : Strip system tests patch000 patch009 :=
  Strip.append part000_004 part005_009 (by unfold Patch.touches;decide +kernel) edge004
lemma part010_011 : Strip system tests patch010 patch011 :=
  Strip.append checked010.strip checked011.strip (by unfold Patch.touches;decide +kernel) edge010
lemma part010_012 : Strip system tests patch010 patch012 :=
  Strip.append part010_011 checked012.strip (by unfold Patch.touches;decide +kernel) edge011
lemma part013_014 : Strip system tests patch013 patch014 :=
  Strip.append checked013.strip checked014.strip (by unfold Patch.touches;decide +kernel) edge013
lemma part010_014 : Strip system tests patch010 patch014 :=
  Strip.append part010_012 part013_014 (by unfold Patch.touches;decide +kernel) edge012
lemma part015_016 : Strip system tests patch015 patch016 :=
  Strip.append checked015.strip checked016.strip (by unfold Patch.touches;decide +kernel) edge015
lemma part015_017 : Strip system tests patch015 patch017 :=
  Strip.append part015_016 checked017.strip (by unfold Patch.touches;decide +kernel) edge016
lemma part018_019 : Strip system tests patch018 patch019 :=
  Strip.append checked018.strip checked019.strip (by unfold Patch.touches;decide +kernel) edge018
lemma part015_019 : Strip system tests patch015 patch019 :=
  Strip.append part015_017 part018_019 (by unfold Patch.touches;decide +kernel) edge017
lemma part010_019 : Strip system tests patch010 patch019 :=
  Strip.append part010_014 part015_019 (by unfold Patch.touches;decide +kernel) edge014
lemma part000_019 : Strip system tests patch000 patch019 :=
  Strip.append part000_009 part010_019 (by unfold Patch.touches;decide +kernel) edge009
lemma part020_021 : Strip system tests patch020 patch021 :=
  Strip.append checked020.strip checked021.strip (by unfold Patch.touches;decide +kernel) edge020
lemma part020_022 : Strip system tests patch020 patch022 :=
  Strip.append part020_021 checked022.strip (by unfold Patch.touches;decide +kernel) edge021
lemma part023_024 : Strip system tests patch023 patch024 :=
  Strip.append checked023.strip checked024.strip (by unfold Patch.touches;decide +kernel) edge023
lemma part020_024 : Strip system tests patch020 patch024 :=
  Strip.append part020_022 part023_024 (by unfold Patch.touches;decide +kernel) edge022
lemma part025_026 : Strip system tests patch025 patch026 :=
  Strip.append checked025.strip checked026.strip (by unfold Patch.touches;decide +kernel) edge025
lemma part025_027 : Strip system tests patch025 patch027 :=
  Strip.append part025_026 checked027.strip (by unfold Patch.touches;decide +kernel) edge026
lemma part028_029 : Strip system tests patch028 patch029 :=
  Strip.append checked028.strip checked029.strip (by unfold Patch.touches;decide +kernel) edge028
lemma part025_029 : Strip system tests patch025 patch029 :=
  Strip.append part025_027 part028_029 (by unfold Patch.touches;decide +kernel) edge027
lemma part020_029 : Strip system tests patch020 patch029 :=
  Strip.append part020_024 part025_029 (by unfold Patch.touches;decide +kernel) edge024
lemma part030_031 : Strip system tests patch030 patch031 :=
  Strip.append checked030.strip checked031.strip (by unfold Patch.touches;decide +kernel) edge030
lemma part030_032 : Strip system tests patch030 patch032 :=
  Strip.append part030_031 checked032.strip (by unfold Patch.touches;decide +kernel) edge031
lemma part033_034 : Strip system tests patch033 patch034 :=
  Strip.append checked033.strip checked034.strip (by unfold Patch.touches;decide +kernel) edge033
lemma part030_034 : Strip system tests patch030 patch034 :=
  Strip.append part030_032 part033_034 (by unfold Patch.touches;decide +kernel) edge032
lemma part035_036 : Strip system tests patch035 patch036 :=
  Strip.append checked035.strip checked036.strip (by unfold Patch.touches;decide +kernel) edge035
lemma part035_037 : Strip system tests patch035 patch037 :=
  Strip.append part035_036 checked037.strip (by unfold Patch.touches;decide +kernel) edge036
lemma part038_039 : Strip system tests patch038 patch039 :=
  Strip.append checked038.strip checked039.strip (by unfold Patch.touches;decide +kernel) edge038
lemma part035_039 : Strip system tests patch035 patch039 :=
  Strip.append part035_037 part038_039 (by unfold Patch.touches;decide +kernel) edge037
lemma part030_039 : Strip system tests patch030 patch039 :=
  Strip.append part030_034 part035_039 (by unfold Patch.touches;decide +kernel) edge034
lemma part020_039 : Strip system tests patch020 patch039 :=
  Strip.append part020_029 part030_039 (by unfold Patch.touches;decide +kernel) edge029
lemma part000_039 : Strip system tests patch000 patch039 :=
  Strip.append part000_019 part020_039 (by unfold Patch.touches;decide +kernel) edge019
lemma part040_041 : Strip system tests patch040 patch041 :=
  Strip.append checked040.strip checked041.strip (by unfold Patch.touches;decide +kernel) edge040
lemma part040_042 : Strip system tests patch040 patch042 :=
  Strip.append part040_041 checked042.strip (by unfold Patch.touches;decide +kernel) edge041
lemma part043_044 : Strip system tests patch043 patch044 :=
  Strip.append checked043.strip checked044.strip (by unfold Patch.touches;decide +kernel) edge043
lemma part040_044 : Strip system tests patch040 patch044 :=
  Strip.append part040_042 part043_044 (by unfold Patch.touches;decide +kernel) edge042
lemma part045_046 : Strip system tests patch045 patch046 :=
  Strip.append checked045.strip checked046.strip (by unfold Patch.touches;decide +kernel) edge045
lemma part045_047 : Strip system tests patch045 patch047 :=
  Strip.append part045_046 checked047.strip (by unfold Patch.touches;decide +kernel) edge046
lemma part048_049 : Strip system tests patch048 patch049 :=
  Strip.append checked048.strip checked049.strip (by unfold Patch.touches;decide +kernel) edge048
lemma part045_049 : Strip system tests patch045 patch049 :=
  Strip.append part045_047 part048_049 (by unfold Patch.touches;decide +kernel) edge047
lemma part040_049 : Strip system tests patch040 patch049 :=
  Strip.append part040_044 part045_049 (by unfold Patch.touches;decide +kernel) edge044
lemma part050_051 : Strip system tests patch050 patch051 :=
  Strip.append checked050.strip checked051.strip (by unfold Patch.touches;decide +kernel) edge050
lemma part050_052 : Strip system tests patch050 patch052 :=
  Strip.append part050_051 checked052.strip (by unfold Patch.touches;decide +kernel) edge051
lemma part053_054 : Strip system tests patch053 patch054 :=
  Strip.append checked053.strip checked054.strip (by unfold Patch.touches;decide +kernel) edge053
lemma part050_054 : Strip system tests patch050 patch054 :=
  Strip.append part050_052 part053_054 (by unfold Patch.touches;decide +kernel) edge052
lemma part055_056 : Strip system tests patch055 patch056 :=
  Strip.append checked055.strip checked056.strip (by unfold Patch.touches;decide +kernel) edge055
lemma part055_057 : Strip system tests patch055 patch057 :=
  Strip.append part055_056 checked057.strip (by unfold Patch.touches;decide +kernel) edge056
lemma part058_059 : Strip system tests patch058 patch059 :=
  Strip.append checked058.strip checked059.strip (by unfold Patch.touches;decide +kernel) edge058
lemma part055_059 : Strip system tests patch055 patch059 :=
  Strip.append part055_057 part058_059 (by unfold Patch.touches;decide +kernel) edge057
lemma part050_059 : Strip system tests patch050 patch059 :=
  Strip.append part050_054 part055_059 (by unfold Patch.touches;decide +kernel) edge054
lemma part040_059 : Strip system tests patch040 patch059 :=
  Strip.append part040_049 part050_059 (by unfold Patch.touches;decide +kernel) edge049
lemma part060_061 : Strip system tests patch060 patch061 :=
  Strip.append checked060.strip checked061.strip (by unfold Patch.touches;decide +kernel) edge060
lemma part060_062 : Strip system tests patch060 patch062 :=
  Strip.append part060_061 checked062.strip (by unfold Patch.touches;decide +kernel) edge061
lemma part063_064 : Strip system tests patch063 patch064 :=
  Strip.append checked063.strip checked064.strip (by unfold Patch.touches;decide +kernel) edge063
lemma part060_064 : Strip system tests patch060 patch064 :=
  Strip.append part060_062 part063_064 (by unfold Patch.touches;decide +kernel) edge062
lemma part065_066 : Strip system tests patch065 patch066 :=
  Strip.append checked065.strip checked066.strip (by unfold Patch.touches;decide +kernel) edge065
lemma part065_067 : Strip system tests patch065 patch067 :=
  Strip.append part065_066 checked067.strip (by unfold Patch.touches;decide +kernel) edge066
lemma part068_069 : Strip system tests patch068 patch069 :=
  Strip.append checked068.strip checked069.strip (by unfold Patch.touches;decide +kernel) edge068
lemma part065_069 : Strip system tests patch065 patch069 :=
  Strip.append part065_067 part068_069 (by unfold Patch.touches;decide +kernel) edge067
lemma part060_069 : Strip system tests patch060 patch069 :=
  Strip.append part060_064 part065_069 (by unfold Patch.touches;decide +kernel) edge064
lemma part070_071 : Strip system tests patch070 patch071 :=
  Strip.append checked070.strip checked071.strip (by unfold Patch.touches;decide +kernel) edge070
lemma part070_072 : Strip system tests patch070 patch072 :=
  Strip.append part070_071 checked072.strip (by unfold Patch.touches;decide +kernel) edge071
lemma part073_074 : Strip system tests patch073 patch074 :=
  Strip.append checked073.strip checked074.strip (by unfold Patch.touches;decide +kernel) edge073
lemma part070_074 : Strip system tests patch070 patch074 :=
  Strip.append part070_072 part073_074 (by unfold Patch.touches;decide +kernel) edge072
lemma part075_076 : Strip system tests patch075 patch076 :=
  Strip.append checked075.strip checked076.strip (by unfold Patch.touches;decide +kernel) edge075
lemma part075_077 : Strip system tests patch075 patch077 :=
  Strip.append part075_076 checked077.strip (by unfold Patch.touches;decide +kernel) edge076
lemma part078_079 : Strip system tests patch078 patch079 :=
  Strip.append checked078.strip checked079.strip (by unfold Patch.touches;decide +kernel) edge078
lemma part075_079 : Strip system tests patch075 patch079 :=
  Strip.append part075_077 part078_079 (by unfold Patch.touches;decide +kernel) edge077
lemma part070_079 : Strip system tests patch070 patch079 :=
  Strip.append part070_074 part075_079 (by unfold Patch.touches;decide +kernel) edge074
lemma part060_079 : Strip system tests patch060 patch079 :=
  Strip.append part060_069 part070_079 (by unfold Patch.touches;decide +kernel) edge069
lemma part040_079 : Strip system tests patch040 patch079 :=
  Strip.append part040_059 part060_079 (by unfold Patch.touches;decide +kernel) edge059
lemma part000_079 : Strip system tests patch000 patch079 :=
  Strip.append part000_039 part040_079 (by unfold Patch.touches;decide +kernel) edge039
lemma part080_081 : Strip system tests patch080 patch081 :=
  Strip.append checked080.strip checked081.strip (by unfold Patch.touches;decide +kernel) edge080
lemma part080_082 : Strip system tests patch080 patch082 :=
  Strip.append part080_081 checked082.strip (by unfold Patch.touches;decide +kernel) edge081
lemma part083_084 : Strip system tests patch083 patch084 :=
  Strip.append checked083.strip checked084.strip (by unfold Patch.touches;decide +kernel) edge083
lemma part080_084 : Strip system tests patch080 patch084 :=
  Strip.append part080_082 part083_084 (by unfold Patch.touches;decide +kernel) edge082
lemma part085_086 : Strip system tests patch085 patch086 :=
  Strip.append checked085.strip checked086.strip (by unfold Patch.touches;decide +kernel) edge085
lemma part085_087 : Strip system tests patch085 patch087 :=
  Strip.append part085_086 checked087.strip (by unfold Patch.touches;decide +kernel) edge086
lemma part088_089 : Strip system tests patch088 patch089 :=
  Strip.append checked088.strip checked089.strip (by unfold Patch.touches;decide +kernel) edge088
lemma part085_089 : Strip system tests patch085 patch089 :=
  Strip.append part085_087 part088_089 (by unfold Patch.touches;decide +kernel) edge087
lemma part080_089 : Strip system tests patch080 patch089 :=
  Strip.append part080_084 part085_089 (by unfold Patch.touches;decide +kernel) edge084
lemma part090_091 : Strip system tests patch090 patch091 :=
  Strip.append checked090.strip checked091.strip (by unfold Patch.touches;decide +kernel) edge090
lemma part090_092 : Strip system tests patch090 patch092 :=
  Strip.append part090_091 checked092.strip (by unfold Patch.touches;decide +kernel) edge091
lemma part093_094 : Strip system tests patch093 patch094 :=
  Strip.append checked093.strip checked094.strip (by unfold Patch.touches;decide +kernel) edge093
lemma part090_094 : Strip system tests patch090 patch094 :=
  Strip.append part090_092 part093_094 (by unfold Patch.touches;decide +kernel) edge092
lemma part095_096 : Strip system tests patch095 patch096 :=
  Strip.append checked095.strip checked096.strip (by unfold Patch.touches;decide +kernel) edge095
lemma part095_097 : Strip system tests patch095 patch097 :=
  Strip.append part095_096 checked097.strip (by unfold Patch.touches;decide +kernel) edge096
lemma part098_099 : Strip system tests patch098 patch099 :=
  Strip.append checked098.strip checked099.strip (by unfold Patch.touches;decide +kernel) edge098
lemma part095_099 : Strip system tests patch095 patch099 :=
  Strip.append part095_097 part098_099 (by unfold Patch.touches;decide +kernel) edge097
lemma part090_099 : Strip system tests patch090 patch099 :=
  Strip.append part090_094 part095_099 (by unfold Patch.touches;decide +kernel) edge094
lemma part080_099 : Strip system tests patch080 patch099 :=
  Strip.append part080_089 part090_099 (by unfold Patch.touches;decide +kernel) edge089
lemma part100_101 : Strip system tests patch100 patch101 :=
  Strip.append checked100.strip checked101.strip (by unfold Patch.touches;decide +kernel) edge100
lemma part100_102 : Strip system tests patch100 patch102 :=
  Strip.append part100_101 checked102.strip (by unfold Patch.touches;decide +kernel) edge101
lemma part103_104 : Strip system tests patch103 patch104 :=
  Strip.append checked103.strip checked104.strip (by unfold Patch.touches;decide +kernel) edge103
lemma part100_104 : Strip system tests patch100 patch104 :=
  Strip.append part100_102 part103_104 (by unfold Patch.touches;decide +kernel) edge102
lemma part105_106 : Strip system tests patch105 patch106 :=
  Strip.append checked105.strip checked106.strip (by unfold Patch.touches;decide +kernel) edge105
lemma part105_107 : Strip system tests patch105 patch107 :=
  Strip.append part105_106 checked107.strip (by unfold Patch.touches;decide +kernel) edge106
lemma part108_109 : Strip system tests patch108 patch109 :=
  Strip.append checked108.strip checked109.strip (by unfold Patch.touches;decide +kernel) edge108
lemma part105_109 : Strip system tests patch105 patch109 :=
  Strip.append part105_107 part108_109 (by unfold Patch.touches;decide +kernel) edge107
lemma part100_109 : Strip system tests patch100 patch109 :=
  Strip.append part100_104 part105_109 (by unfold Patch.touches;decide +kernel) edge104
lemma part110_111 : Strip system tests patch110 patch111 :=
  Strip.append checked110.strip checked111.strip (by unfold Patch.touches;decide +kernel) edge110
lemma part110_112 : Strip system tests patch110 patch112 :=
  Strip.append part110_111 checked112.strip (by unfold Patch.touches;decide +kernel) edge111
lemma part113_114 : Strip system tests patch113 patch114 :=
  Strip.append checked113.strip checked114.strip (by unfold Patch.touches;decide +kernel) edge113
lemma part110_114 : Strip system tests patch110 patch114 :=
  Strip.append part110_112 part113_114 (by unfold Patch.touches;decide +kernel) edge112
lemma part115_116 : Strip system tests patch115 patch116 :=
  Strip.append checked115.strip checked116.strip (by unfold Patch.touches;decide +kernel) edge115
lemma part115_117 : Strip system tests patch115 patch117 :=
  Strip.append part115_116 checked117.strip (by unfold Patch.touches;decide +kernel) edge116
lemma part118_119 : Strip system tests patch118 patch119 :=
  Strip.append checked118.strip checked119.strip (by unfold Patch.touches;decide +kernel) edge118
lemma part115_119 : Strip system tests patch115 patch119 :=
  Strip.append part115_117 part118_119 (by unfold Patch.touches;decide +kernel) edge117
lemma part110_119 : Strip system tests patch110 patch119 :=
  Strip.append part110_114 part115_119 (by unfold Patch.touches;decide +kernel) edge114
lemma part100_119 : Strip system tests patch100 patch119 :=
  Strip.append part100_109 part110_119 (by unfold Patch.touches;decide +kernel) edge109
lemma part080_119 : Strip system tests patch080 patch119 :=
  Strip.append part080_099 part100_119 (by unfold Patch.touches;decide +kernel) edge099
lemma part120_121 : Strip system tests patch120 patch121 :=
  Strip.append checked120.strip checked121.strip (by unfold Patch.touches;decide +kernel) edge120
lemma part120_122 : Strip system tests patch120 patch122 :=
  Strip.append part120_121 checked122.strip (by unfold Patch.touches;decide +kernel) edge121
lemma part123_124 : Strip system tests patch123 patch124 :=
  Strip.append checked123.strip checked124.strip (by unfold Patch.touches;decide +kernel) edge123
lemma part120_124 : Strip system tests patch120 patch124 :=
  Strip.append part120_122 part123_124 (by unfold Patch.touches;decide +kernel) edge122
lemma part125_126 : Strip system tests patch125 patch126 :=
  Strip.append checked125.strip checked126.strip (by unfold Patch.touches;decide +kernel) edge125
lemma part125_127 : Strip system tests patch125 patch127 :=
  Strip.append part125_126 checked127.strip (by unfold Patch.touches;decide +kernel) edge126
lemma part128_129 : Strip system tests patch128 patch129 :=
  Strip.append checked128.strip checked129.strip (by unfold Patch.touches;decide +kernel) edge128
lemma part125_129 : Strip system tests patch125 patch129 :=
  Strip.append part125_127 part128_129 (by unfold Patch.touches;decide +kernel) edge127
lemma part120_129 : Strip system tests patch120 patch129 :=
  Strip.append part120_124 part125_129 (by unfold Patch.touches;decide +kernel) edge124
lemma part130_131 : Strip system tests patch130 patch131 :=
  Strip.append checked130.strip checked131.strip (by unfold Patch.touches;decide +kernel) edge130
lemma part130_132 : Strip system tests patch130 patch132 :=
  Strip.append part130_131 checked132.strip (by unfold Patch.touches;decide +kernel) edge131
lemma part133_134 : Strip system tests patch133 patch134 :=
  Strip.append checked133.strip checked134.strip (by unfold Patch.touches;decide +kernel) edge133
lemma part130_134 : Strip system tests patch130 patch134 :=
  Strip.append part130_132 part133_134 (by unfold Patch.touches;decide +kernel) edge132
lemma part135_136 : Strip system tests patch135 patch136 :=
  Strip.append checked135.strip checked136.strip (by unfold Patch.touches;decide +kernel) edge135
lemma part135_137 : Strip system tests patch135 patch137 :=
  Strip.append part135_136 checked137.strip (by unfold Patch.touches;decide +kernel) edge136
lemma part138_139 : Strip system tests patch138 patch139 :=
  Strip.append checked138.strip checked139.strip (by unfold Patch.touches;decide +kernel) edge138
lemma part135_139 : Strip system tests patch135 patch139 :=
  Strip.append part135_137 part138_139 (by unfold Patch.touches;decide +kernel) edge137
lemma part130_139 : Strip system tests patch130 patch139 :=
  Strip.append part130_134 part135_139 (by unfold Patch.touches;decide +kernel) edge134
lemma part120_139 : Strip system tests patch120 patch139 :=
  Strip.append part120_129 part130_139 (by unfold Patch.touches;decide +kernel) edge129
lemma part140_141 : Strip system tests patch140 patch141 :=
  Strip.append checked140.strip checked141.strip (by unfold Patch.touches;decide +kernel) edge140
lemma part140_142 : Strip system tests patch140 patch142 :=
  Strip.append part140_141 checked142.strip (by unfold Patch.touches;decide +kernel) edge141
lemma part143_144 : Strip system tests patch143 patch144 :=
  Strip.append checked143.strip checked144.strip (by unfold Patch.touches;decide +kernel) edge143
lemma part140_144 : Strip system tests patch140 patch144 :=
  Strip.append part140_142 part143_144 (by unfold Patch.touches;decide +kernel) edge142
lemma part145_146 : Strip system tests patch145 patch146 :=
  Strip.append checked145.strip checked146.strip (by unfold Patch.touches;decide +kernel) edge145
lemma part145_147 : Strip system tests patch145 patch147 :=
  Strip.append part145_146 checked147.strip (by unfold Patch.touches;decide +kernel) edge146
lemma part148_149 : Strip system tests patch148 patch149 :=
  Strip.append checked148.strip checked149.strip (by unfold Patch.touches;decide +kernel) edge148
lemma part145_149 : Strip system tests patch145 patch149 :=
  Strip.append part145_147 part148_149 (by unfold Patch.touches;decide +kernel) edge147
lemma part140_149 : Strip system tests patch140 patch149 :=
  Strip.append part140_144 part145_149 (by unfold Patch.touches;decide +kernel) edge144
lemma part150_151 : Strip system tests patch150 patch151 :=
  Strip.append checked150.strip checked151.strip (by unfold Patch.touches;decide +kernel) edge150
lemma part150_152 : Strip system tests patch150 patch152 :=
  Strip.append part150_151 checked152.strip (by unfold Patch.touches;decide +kernel) edge151
lemma part153_154 : Strip system tests patch153 patch154 :=
  Strip.append checked153.strip checked154.strip (by unfold Patch.touches;decide +kernel) edge153
lemma part150_154 : Strip system tests patch150 patch154 :=
  Strip.append part150_152 part153_154 (by unfold Patch.touches;decide +kernel) edge152
lemma part155_156 : Strip system tests patch155 patch156 :=
  Strip.append checked155.strip checked156.strip (by unfold Patch.touches;decide +kernel) edge155
lemma part157_158 : Strip system tests patch157 patch158 :=
  Strip.append checked157.strip checked158.strip (by unfold Patch.touches;decide +kernel) edge157
lemma part155_158 : Strip system tests patch155 patch158 :=
  Strip.append part155_156 part157_158 (by unfold Patch.touches;decide +kernel) edge156
lemma part150_158 : Strip system tests patch150 patch158 :=
  Strip.append part150_154 part155_158 (by unfold Patch.touches;decide +kernel) edge154
lemma part140_158 : Strip system tests patch140 patch158 :=
  Strip.append part140_149 part150_158 (by unfold Patch.touches;decide +kernel) edge149
lemma part120_158 : Strip system tests patch120 patch158 :=
  Strip.append part120_139 part140_158 (by unfold Patch.touches;decide +kernel) edge139
lemma part080_158 : Strip system tests patch080 patch158 :=
  Strip.append part080_119 part120_158 (by unfold Patch.touches;decide +kernel) edge119
lemma part000_158 : Strip system tests patch000 patch158 :=
  Strip.append part000_079 part080_158 (by unfold Patch.touches;decide +kernel) edge079
theorem covered : FamilyOn cfg system tests patch000.left patch158.right := part000_158.family
end PL01.Family.TwoQuery.Slate.Alpha

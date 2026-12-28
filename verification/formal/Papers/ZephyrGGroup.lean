import Papers.ZephyrGPack000
import Papers.ZephyrGPack001
import Papers.ZephyrGPack002
import Papers.ZephyrGPack003
import Papers.ZephyrGPack004
import Papers.ZephyrGPack005
import Papers.ZephyrGPack006
import Papers.ZephyrGPack007
import Papers.ZephyrGPack008
import Papers.ZephyrGPack009
import Papers.ZephyrGPack010
namespace PL01.Family.TwoQuery.Slate.Profit.Gamma
open PL01.Family.TwoQuery.Slate.Gamma
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
lemma group000_001 : Plane.Sweep system tests (Passed indicator .falls system tests) patch000 patch001 :=
  Plane.Sweep.join cell000 cell001 (by unfold Patch.touches;decide +kernel) edge000
lemma group002_003 : Plane.Sweep system tests (Passed indicator .falls system tests) patch002 patch003 :=
  Plane.Sweep.join cell002 cell003 (by unfold Patch.touches;decide +kernel) edge002
lemma group000_003 : Plane.Sweep system tests (Passed indicator .falls system tests) patch000 patch003 :=
  Plane.Sweep.join group000_001 group002_003 (by unfold Patch.touches;decide +kernel) edge001
lemma group004_005 : Plane.Sweep system tests (Passed indicator .falls system tests) patch004 patch005 :=
  Plane.Sweep.join cell004 cell005 (by unfold Patch.touches;decide +kernel) edge004
lemma group004_006 : Plane.Sweep system tests (Passed indicator .falls system tests) patch004 patch006 :=
  Plane.Sweep.join group004_005 cell006 (by unfold Patch.touches;decide +kernel) edge005
lemma group000_006 : Plane.Sweep system tests (Passed indicator .falls system tests) patch000 patch006 :=
  Plane.Sweep.join group000_003 group004_006 (by unfold Patch.touches;decide +kernel) edge003
lemma group007_008 : Plane.Sweep system tests (Passed indicator .falls system tests) patch007 patch008 :=
  Plane.Sweep.join cell007 cell008 (by unfold Patch.touches;decide +kernel) edge007
lemma group009_010 : Plane.Sweep system tests (Passed indicator .falls system tests) patch009 patch010 :=
  Plane.Sweep.join cell009 cell010 (by unfold Patch.touches;decide +kernel) edge009
lemma group007_010 : Plane.Sweep system tests (Passed indicator .falls system tests) patch007 patch010 :=
  Plane.Sweep.join group007_008 group009_010 (by unfold Patch.touches;decide +kernel) edge008
lemma group011_012 : Plane.Sweep system tests (Passed indicator .falls system tests) patch011 patch012 :=
  Plane.Sweep.join cell011 cell012 (by unfold Patch.touches;decide +kernel) edge011
lemma group011_013 : Plane.Sweep system tests (Passed indicator .falls system tests) patch011 patch013 :=
  Plane.Sweep.join group011_012 cell013 (by unfold Patch.touches;decide +kernel) edge012
lemma group007_013 : Plane.Sweep system tests (Passed indicator .falls system tests) patch007 patch013 :=
  Plane.Sweep.join group007_010 group011_013 (by unfold Patch.touches;decide +kernel) edge010
lemma group000_013 : Plane.Sweep system tests (Passed indicator .falls system tests) patch000 patch013 :=
  Plane.Sweep.join group000_006 group007_013 (by unfold Patch.touches;decide +kernel) edge006
lemma group014_015 : Plane.Sweep system tests (Passed indicator .falls system tests) patch014 patch015 :=
  Plane.Sweep.join cell014 cell015 (by unfold Patch.touches;decide +kernel) edge014
lemma group016_017 : Plane.Sweep system tests (Passed indicator .falls system tests) patch016 patch017 :=
  Plane.Sweep.join cell016 cell017 (by unfold Patch.touches;decide +kernel) edge016
lemma group014_017 : Plane.Sweep system tests (Passed indicator .falls system tests) patch014 patch017 :=
  Plane.Sweep.join group014_015 group016_017 (by unfold Patch.touches;decide +kernel) edge015
lemma group018_019 : Plane.Sweep system tests (Passed indicator .falls system tests) patch018 patch019 :=
  Plane.Sweep.join cell018 cell019 (by unfold Patch.touches;decide +kernel) edge018
lemma group018_020 : Plane.Sweep system tests (Passed indicator .falls system tests) patch018 patch020 :=
  Plane.Sweep.join group018_019 cell020 (by unfold Patch.touches;decide +kernel) edge019
lemma group014_020 : Plane.Sweep system tests (Passed indicator .falls system tests) patch014 patch020 :=
  Plane.Sweep.join group014_017 group018_020 (by unfold Patch.touches;decide +kernel) edge017
lemma group021_022 : Plane.Sweep system tests (Passed indicator .falls system tests) patch021 patch022 :=
  Plane.Sweep.join cell021 cell022 (by unfold Patch.touches;decide +kernel) edge021
lemma group021_023 : Plane.Sweep system tests (Passed indicator .falls system tests) patch021 patch023 :=
  Plane.Sweep.join group021_022 cell023 (by unfold Patch.touches;decide +kernel) edge022
lemma group024_025 : Plane.Sweep system tests (Passed indicator .falls system tests) patch024 patch025 :=
  Plane.Sweep.join cell024 cell025 (by unfold Patch.touches;decide +kernel) edge024
lemma group024_026 : Plane.Sweep system tests (Passed indicator .falls system tests) patch024 patch026 :=
  Plane.Sweep.join group024_025 cell026 (by unfold Patch.touches;decide +kernel) edge025
lemma group021_026 : Plane.Sweep system tests (Passed indicator .falls system tests) patch021 patch026 :=
  Plane.Sweep.join group021_023 group024_026 (by unfold Patch.touches;decide +kernel) edge023
lemma group014_026 : Plane.Sweep system tests (Passed indicator .falls system tests) patch014 patch026 :=
  Plane.Sweep.join group014_020 group021_026 (by unfold Patch.touches;decide +kernel) edge020
lemma group000_026 : Plane.Sweep system tests (Passed indicator .falls system tests) patch000 patch026 :=
  Plane.Sweep.join group000_013 group014_026 (by unfold Patch.touches;decide +kernel) edge013
lemma group027_028 : Plane.Sweep system tests (Passed indicator .falls system tests) patch027 patch028 :=
  Plane.Sweep.join cell027 cell028 (by unfold Patch.touches;decide +kernel) edge027
lemma group029_030 : Plane.Sweep system tests (Passed indicator .falls system tests) patch029 patch030 :=
  Plane.Sweep.join cell029 cell030 (by unfold Patch.touches;decide +kernel) edge029
lemma group027_030 : Plane.Sweep system tests (Passed indicator .falls system tests) patch027 patch030 :=
  Plane.Sweep.join group027_028 group029_030 (by unfold Patch.touches;decide +kernel) edge028
lemma group031_032 : Plane.Sweep system tests (Passed indicator .falls system tests) patch031 patch032 :=
  Plane.Sweep.join cell031 cell032 (by unfold Patch.touches;decide +kernel) edge031
lemma group031_033 : Plane.Sweep system tests (Passed indicator .falls system tests) patch031 patch033 :=
  Plane.Sweep.join group031_032 cell033 (by unfold Patch.touches;decide +kernel) edge032
lemma group027_033 : Plane.Sweep system tests (Passed indicator .falls system tests) patch027 patch033 :=
  Plane.Sweep.join group027_030 group031_033 (by unfold Patch.touches;decide +kernel) edge030
lemma group034_035 : Plane.Sweep system tests (Passed indicator .falls system tests) patch034 patch035 :=
  Plane.Sweep.join cell034 cell035 (by unfold Patch.touches;decide +kernel) edge034
lemma group034_036 : Plane.Sweep system tests (Passed indicator .falls system tests) patch034 patch036 :=
  Plane.Sweep.join group034_035 cell036 (by unfold Patch.touches;decide +kernel) edge035
lemma group037_038 : Plane.Sweep system tests (Passed indicator .falls system tests) patch037 patch038 :=
  Plane.Sweep.join cell037 cell038 (by unfold Patch.touches;decide +kernel) edge037
lemma group037_039 : Plane.Sweep system tests (Passed indicator .falls system tests) patch037 patch039 :=
  Plane.Sweep.join group037_038 cell039 (by unfold Patch.touches;decide +kernel) edge038
lemma group034_039 : Plane.Sweep system tests (Passed indicator .falls system tests) patch034 patch039 :=
  Plane.Sweep.join group034_036 group037_039 (by unfold Patch.touches;decide +kernel) edge036
lemma group027_039 : Plane.Sweep system tests (Passed indicator .falls system tests) patch027 patch039 :=
  Plane.Sweep.join group027_033 group034_039 (by unfold Patch.touches;decide +kernel) edge033
lemma group040_041 : Plane.Sweep system tests (Passed indicator .falls system tests) patch040 patch041 :=
  Plane.Sweep.join cell040 cell041 (by unfold Patch.touches;decide +kernel) edge040
lemma group042_043 : Plane.Sweep system tests (Passed indicator .falls system tests) patch042 patch043 :=
  Plane.Sweep.join cell042 cell043 (by unfold Patch.touches;decide +kernel) edge042
lemma group040_043 : Plane.Sweep system tests (Passed indicator .falls system tests) patch040 patch043 :=
  Plane.Sweep.join group040_041 group042_043 (by unfold Patch.touches;decide +kernel) edge041
lemma group044_045 : Plane.Sweep system tests (Passed indicator .falls system tests) patch044 patch045 :=
  Plane.Sweep.join cell044 cell045 (by unfold Patch.touches;decide +kernel) edge044
lemma group044_046 : Plane.Sweep system tests (Passed indicator .falls system tests) patch044 patch046 :=
  Plane.Sweep.join group044_045 cell046 (by unfold Patch.touches;decide +kernel) edge045
lemma group040_046 : Plane.Sweep system tests (Passed indicator .falls system tests) patch040 patch046 :=
  Plane.Sweep.join group040_043 group044_046 (by unfold Patch.touches;decide +kernel) edge043
lemma group047_048 : Plane.Sweep system tests (Passed indicator .falls system tests) patch047 patch048 :=
  Plane.Sweep.join cell047 cell048 (by unfold Patch.touches;decide +kernel) edge047
lemma group047_049 : Plane.Sweep system tests (Passed indicator .falls system tests) patch047 patch049 :=
  Plane.Sweep.join group047_048 cell049 (by unfold Patch.touches;decide +kernel) edge048
lemma group050_051 : Plane.Sweep system tests (Passed indicator .falls system tests) patch050 patch051 :=
  Plane.Sweep.join cell050 cell051 (by unfold Patch.touches;decide +kernel) edge050
lemma group050_052 : Plane.Sweep system tests (Passed indicator .falls system tests) patch050 patch052 :=
  Plane.Sweep.join group050_051 cell052 (by unfold Patch.touches;decide +kernel) edge051
lemma group047_052 : Plane.Sweep system tests (Passed indicator .falls system tests) patch047 patch052 :=
  Plane.Sweep.join group047_049 group050_052 (by unfold Patch.touches;decide +kernel) edge049
lemma group040_052 : Plane.Sweep system tests (Passed indicator .falls system tests) patch040 patch052 :=
  Plane.Sweep.join group040_046 group047_052 (by unfold Patch.touches;decide +kernel) edge046
lemma group027_052 : Plane.Sweep system tests (Passed indicator .falls system tests) patch027 patch052 :=
  Plane.Sweep.join group027_039 group040_052 (by unfold Patch.touches;decide +kernel) edge039
lemma group000_052 : Plane.Sweep system tests (Passed indicator .falls system tests) patch000 patch052 :=
  Plane.Sweep.join group000_026 group027_052 (by unfold Patch.touches;decide +kernel) edge026
lemma group053_054 : Plane.Sweep system tests (Passed indicator .falls system tests) patch053 patch054 :=
  Plane.Sweep.join cell053 cell054 (by unfold Patch.touches;decide +kernel) edge053
lemma group055_056 : Plane.Sweep system tests (Passed indicator .falls system tests) patch055 patch056 :=
  Plane.Sweep.join cell055 cell056 (by unfold Patch.touches;decide +kernel) edge055
lemma group053_056 : Plane.Sweep system tests (Passed indicator .falls system tests) patch053 patch056 :=
  Plane.Sweep.join group053_054 group055_056 (by unfold Patch.touches;decide +kernel) edge054
lemma group057_058 : Plane.Sweep system tests (Passed indicator .falls system tests) patch057 patch058 :=
  Plane.Sweep.join cell057 cell058 (by unfold Patch.touches;decide +kernel) edge057
lemma group057_059 : Plane.Sweep system tests (Passed indicator .falls system tests) patch057 patch059 :=
  Plane.Sweep.join group057_058 cell059 (by unfold Patch.touches;decide +kernel) edge058
lemma group053_059 : Plane.Sweep system tests (Passed indicator .falls system tests) patch053 patch059 :=
  Plane.Sweep.join group053_056 group057_059 (by unfold Patch.touches;decide +kernel) edge056
lemma group060_061 : Plane.Sweep system tests (Passed indicator .falls system tests) patch060 patch061 :=
  Plane.Sweep.join cell060 cell061 (by unfold Patch.touches;decide +kernel) edge060
lemma group060_062 : Plane.Sweep system tests (Passed indicator .falls system tests) patch060 patch062 :=
  Plane.Sweep.join group060_061 cell062 (by unfold Patch.touches;decide +kernel) edge061
lemma group063_064 : Plane.Sweep system tests (Passed indicator .falls system tests) patch063 patch064 :=
  Plane.Sweep.join cell063 cell064 (by unfold Patch.touches;decide +kernel) edge063
lemma group063_065 : Plane.Sweep system tests (Passed indicator .falls system tests) patch063 patch065 :=
  Plane.Sweep.join group063_064 cell065 (by unfold Patch.touches;decide +kernel) edge064
lemma group060_065 : Plane.Sweep system tests (Passed indicator .falls system tests) patch060 patch065 :=
  Plane.Sweep.join group060_062 group063_065 (by unfold Patch.touches;decide +kernel) edge062
lemma group053_065 : Plane.Sweep system tests (Passed indicator .falls system tests) patch053 patch065 :=
  Plane.Sweep.join group053_059 group060_065 (by unfold Patch.touches;decide +kernel) edge059
lemma group066_067 : Plane.Sweep system tests (Passed indicator .falls system tests) patch066 patch067 :=
  Plane.Sweep.join cell066 cell067 (by unfold Patch.touches;decide +kernel) edge066
lemma group068_069 : Plane.Sweep system tests (Passed indicator .falls system tests) patch068 patch069 :=
  Plane.Sweep.join cell068 cell069 (by unfold Patch.touches;decide +kernel) edge068
lemma group066_069 : Plane.Sweep system tests (Passed indicator .falls system tests) patch066 patch069 :=
  Plane.Sweep.join group066_067 group068_069 (by unfold Patch.touches;decide +kernel) edge067
lemma group070_071 : Plane.Sweep system tests (Passed indicator .falls system tests) patch070 patch071 :=
  Plane.Sweep.join cell070 cell071 (by unfold Patch.touches;decide +kernel) edge070
lemma group070_072 : Plane.Sweep system tests (Passed indicator .falls system tests) patch070 patch072 :=
  Plane.Sweep.join group070_071 cell072 (by unfold Patch.touches;decide +kernel) edge071
lemma group066_072 : Plane.Sweep system tests (Passed indicator .falls system tests) patch066 patch072 :=
  Plane.Sweep.join group066_069 group070_072 (by unfold Patch.touches;decide +kernel) edge069
lemma group073_074 : Plane.Sweep system tests (Passed indicator .falls system tests) patch073 patch074 :=
  Plane.Sweep.join cell073 cell074 (by unfold Patch.touches;decide +kernel) edge073
lemma group073_075 : Plane.Sweep system tests (Passed indicator .falls system tests) patch073 patch075 :=
  Plane.Sweep.join group073_074 cell075 (by unfold Patch.touches;decide +kernel) edge074
lemma group076_077 : Plane.Sweep system tests (Passed indicator .falls system tests) patch076 patch077 :=
  Plane.Sweep.join cell076 cell077 (by unfold Patch.touches;decide +kernel) edge076
lemma group076_078 : Plane.Sweep system tests (Passed indicator .falls system tests) patch076 patch078 :=
  Plane.Sweep.join group076_077 cell078 (by unfold Patch.touches;decide +kernel) edge077
lemma group073_078 : Plane.Sweep system tests (Passed indicator .falls system tests) patch073 patch078 :=
  Plane.Sweep.join group073_075 group076_078 (by unfold Patch.touches;decide +kernel) edge075
lemma group066_078 : Plane.Sweep system tests (Passed indicator .falls system tests) patch066 patch078 :=
  Plane.Sweep.join group066_072 group073_078 (by unfold Patch.touches;decide +kernel) edge072
lemma group053_078 : Plane.Sweep system tests (Passed indicator .falls system tests) patch053 patch078 :=
  Plane.Sweep.join group053_065 group066_078 (by unfold Patch.touches;decide +kernel) edge065
lemma group079_080 : Plane.Sweep system tests (Passed indicator .falls system tests) patch079 patch080 :=
  Plane.Sweep.join cell079 cell080 (by unfold Patch.touches;decide +kernel) edge079
lemma group081_082 : Plane.Sweep system tests (Passed indicator .falls system tests) patch081 patch082 :=
  Plane.Sweep.join cell081 cell082 (by unfold Patch.touches;decide +kernel) edge081
lemma group079_082 : Plane.Sweep system tests (Passed indicator .falls system tests) patch079 patch082 :=
  Plane.Sweep.join group079_080 group081_082 (by unfold Patch.touches;decide +kernel) edge080
lemma group083_084 : Plane.Sweep system tests (Passed indicator .falls system tests) patch083 patch084 :=
  Plane.Sweep.join cell083 cell084 (by unfold Patch.touches;decide +kernel) edge083
lemma group083_085 : Plane.Sweep system tests (Passed indicator .falls system tests) patch083 patch085 :=
  Plane.Sweep.join group083_084 cell085 (by unfold Patch.touches;decide +kernel) edge084
lemma group079_085 : Plane.Sweep system tests (Passed indicator .falls system tests) patch079 patch085 :=
  Plane.Sweep.join group079_082 group083_085 (by unfold Patch.touches;decide +kernel) edge082
lemma group086_087 : Plane.Sweep system tests (Passed indicator .falls system tests) patch086 patch087 :=
  Plane.Sweep.join cell086 cell087 (by unfold Patch.touches;decide +kernel) edge086
lemma group086_088 : Plane.Sweep system tests (Passed indicator .falls system tests) patch086 patch088 :=
  Plane.Sweep.join group086_087 cell088 (by unfold Patch.touches;decide +kernel) edge087
lemma group089_090 : Plane.Sweep system tests (Passed indicator .falls system tests) patch089 patch090 :=
  Plane.Sweep.join cell089 cell090 (by unfold Patch.touches;decide +kernel) edge089
lemma group089_091 : Plane.Sweep system tests (Passed indicator .falls system tests) patch089 patch091 :=
  Plane.Sweep.join group089_090 cell091 (by unfold Patch.touches;decide +kernel) edge090
lemma group086_091 : Plane.Sweep system tests (Passed indicator .falls system tests) patch086 patch091 :=
  Plane.Sweep.join group086_088 group089_091 (by unfold Patch.touches;decide +kernel) edge088
lemma group079_091 : Plane.Sweep system tests (Passed indicator .falls system tests) patch079 patch091 :=
  Plane.Sweep.join group079_085 group086_091 (by unfold Patch.touches;decide +kernel) edge085
lemma group092_093 : Plane.Sweep system tests (Passed indicator .falls system tests) patch092 patch093 :=
  Plane.Sweep.join cell092 cell093 (by unfold Patch.touches;decide +kernel) edge092
lemma group094_095 : Plane.Sweep system tests (Passed indicator .falls system tests) patch094 patch095 :=
  Plane.Sweep.join cell094 cell095 (by unfold Patch.touches;decide +kernel) edge094
lemma group092_095 : Plane.Sweep system tests (Passed indicator .falls system tests) patch092 patch095 :=
  Plane.Sweep.join group092_093 group094_095 (by unfold Patch.touches;decide +kernel) edge093
lemma group096_097 : Plane.Sweep system tests (Passed indicator .falls system tests) patch096 patch097 :=
  Plane.Sweep.join cell096 cell097 (by unfold Patch.touches;decide +kernel) edge096
lemma group096_098 : Plane.Sweep system tests (Passed indicator .falls system tests) patch096 patch098 :=
  Plane.Sweep.join group096_097 cell098 (by unfold Patch.touches;decide +kernel) edge097
lemma group092_098 : Plane.Sweep system tests (Passed indicator .falls system tests) patch092 patch098 :=
  Plane.Sweep.join group092_095 group096_098 (by unfold Patch.touches;decide +kernel) edge095
lemma group099_100 : Plane.Sweep system tests (Passed indicator .falls system tests) patch099 patch100 :=
  Plane.Sweep.join cell099 cell100 (by unfold Patch.touches;decide +kernel) edge099
lemma group099_101 : Plane.Sweep system tests (Passed indicator .falls system tests) patch099 patch101 :=
  Plane.Sweep.join group099_100 cell101 (by unfold Patch.touches;decide +kernel) edge100
lemma group102_103 : Plane.Sweep system tests (Passed indicator .falls system tests) patch102 patch103 :=
  Plane.Sweep.join cell102 cell103 (by unfold Patch.touches;decide +kernel) edge102
lemma group102_104 : Plane.Sweep system tests (Passed indicator .falls system tests) patch102 patch104 :=
  Plane.Sweep.join group102_103 cell104 (by unfold Patch.touches;decide +kernel) edge103
lemma group099_104 : Plane.Sweep system tests (Passed indicator .falls system tests) patch099 patch104 :=
  Plane.Sweep.join group099_101 group102_104 (by unfold Patch.touches;decide +kernel) edge101
lemma group092_104 : Plane.Sweep system tests (Passed indicator .falls system tests) patch092 patch104 :=
  Plane.Sweep.join group092_098 group099_104 (by unfold Patch.touches;decide +kernel) edge098
lemma group079_104 : Plane.Sweep system tests (Passed indicator .falls system tests) patch079 patch104 :=
  Plane.Sweep.join group079_091 group092_104 (by unfold Patch.touches;decide +kernel) edge091
lemma group053_104 : Plane.Sweep system tests (Passed indicator .falls system tests) patch053 patch104 :=
  Plane.Sweep.join group053_078 group079_104 (by unfold Patch.touches;decide +kernel) edge078
lemma group000_104 : Plane.Sweep system tests (Passed indicator .falls system tests) patch000 patch104 :=
  Plane.Sweep.join group000_052 group053_104 (by unfold Patch.touches;decide +kernel) edge052
theorem all {s : ℝ} (hs : s∈Set.Icc (1816/16384:ℝ) (3696/16384)) :
    DifferentiableAt ℝ (evaluate path indicator) s ∧ Test.fact (evaluate path indicator) s .falls := by
  have h := regular hs
  rw [← first,← last] at hs
  exact group000_104.transfer part000_104 hs path h rfl
end PL01.Family.TwoQuery.Slate.Profit.Gamma

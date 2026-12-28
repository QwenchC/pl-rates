import Papers.ZephyrBPack000
import Papers.ZephyrBPack001
import Papers.ZephyrBPack002
import Papers.ZephyrBPack003
import Papers.ZephyrBPack004
import Papers.ZephyrBPack005
namespace PL01.Family.TwoQuery.Slate.Profit.Beta
open PL01.Family.TwoQuery.Slate.Beta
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
lemma group006_007 : Plane.Sweep system tests (Passed indicator .falls system tests) patch006 patch007 :=
  Plane.Sweep.join cell006 cell007 (by unfold Patch.touches;decide +kernel) edge006
lemma group004_007 : Plane.Sweep system tests (Passed indicator .falls system tests) patch004 patch007 :=
  Plane.Sweep.join group004_005 group006_007 (by unfold Patch.touches;decide +kernel) edge005
lemma group000_007 : Plane.Sweep system tests (Passed indicator .falls system tests) patch000 patch007 :=
  Plane.Sweep.join group000_003 group004_007 (by unfold Patch.touches;decide +kernel) edge003
lemma group008_009 : Plane.Sweep system tests (Passed indicator .falls system tests) patch008 patch009 :=
  Plane.Sweep.join cell008 cell009 (by unfold Patch.touches;decide +kernel) edge008
lemma group010_011 : Plane.Sweep system tests (Passed indicator .falls system tests) patch010 patch011 :=
  Plane.Sweep.join cell010 cell011 (by unfold Patch.touches;decide +kernel) edge010
lemma group008_011 : Plane.Sweep system tests (Passed indicator .falls system tests) patch008 patch011 :=
  Plane.Sweep.join group008_009 group010_011 (by unfold Patch.touches;decide +kernel) edge009
lemma group012_013 : Plane.Sweep system tests (Passed indicator .falls system tests) patch012 patch013 :=
  Plane.Sweep.join cell012 cell013 (by unfold Patch.touches;decide +kernel) edge012
lemma group012_014 : Plane.Sweep system tests (Passed indicator .falls system tests) patch012 patch014 :=
  Plane.Sweep.join group012_013 cell014 (by unfold Patch.touches;decide +kernel) edge013
lemma group008_014 : Plane.Sweep system tests (Passed indicator .falls system tests) patch008 patch014 :=
  Plane.Sweep.join group008_011 group012_014 (by unfold Patch.touches;decide +kernel) edge011
lemma group000_014 : Plane.Sweep system tests (Passed indicator .falls system tests) patch000 patch014 :=
  Plane.Sweep.join group000_007 group008_014 (by unfold Patch.touches;decide +kernel) edge007
lemma group015_016 : Plane.Sweep system tests (Passed indicator .falls system tests) patch015 patch016 :=
  Plane.Sweep.join cell015 cell016 (by unfold Patch.touches;decide +kernel) edge015
lemma group017_018 : Plane.Sweep system tests (Passed indicator .falls system tests) patch017 patch018 :=
  Plane.Sweep.join cell017 cell018 (by unfold Patch.touches;decide +kernel) edge017
lemma group015_018 : Plane.Sweep system tests (Passed indicator .falls system tests) patch015 patch018 :=
  Plane.Sweep.join group015_016 group017_018 (by unfold Patch.touches;decide +kernel) edge016
lemma group019_020 : Plane.Sweep system tests (Passed indicator .falls system tests) patch019 patch020 :=
  Plane.Sweep.join cell019 cell020 (by unfold Patch.touches;decide +kernel) edge019
lemma group019_021 : Plane.Sweep system tests (Passed indicator .falls system tests) patch019 patch021 :=
  Plane.Sweep.join group019_020 cell021 (by unfold Patch.touches;decide +kernel) edge020
lemma group015_021 : Plane.Sweep system tests (Passed indicator .falls system tests) patch015 patch021 :=
  Plane.Sweep.join group015_018 group019_021 (by unfold Patch.touches;decide +kernel) edge018
lemma group022_023 : Plane.Sweep system tests (Passed indicator .falls system tests) patch022 patch023 :=
  Plane.Sweep.join cell022 cell023 (by unfold Patch.touches;decide +kernel) edge022
lemma group024_025 : Plane.Sweep system tests (Passed indicator .falls system tests) patch024 patch025 :=
  Plane.Sweep.join cell024 cell025 (by unfold Patch.touches;decide +kernel) edge024
lemma group022_025 : Plane.Sweep system tests (Passed indicator .falls system tests) patch022 patch025 :=
  Plane.Sweep.join group022_023 group024_025 (by unfold Patch.touches;decide +kernel) edge023
lemma group026_027 : Plane.Sweep system tests (Passed indicator .falls system tests) patch026 patch027 :=
  Plane.Sweep.join cell026 cell027 (by unfold Patch.touches;decide +kernel) edge026
lemma group026_028 : Plane.Sweep system tests (Passed indicator .falls system tests) patch026 patch028 :=
  Plane.Sweep.join group026_027 cell028 (by unfold Patch.touches;decide +kernel) edge027
lemma group022_028 : Plane.Sweep system tests (Passed indicator .falls system tests) patch022 patch028 :=
  Plane.Sweep.join group022_025 group026_028 (by unfold Patch.touches;decide +kernel) edge025
lemma group015_028 : Plane.Sweep system tests (Passed indicator .falls system tests) patch015 patch028 :=
  Plane.Sweep.join group015_021 group022_028 (by unfold Patch.touches;decide +kernel) edge021
lemma group000_028 : Plane.Sweep system tests (Passed indicator .falls system tests) patch000 patch028 :=
  Plane.Sweep.join group000_014 group015_028 (by unfold Patch.touches;decide +kernel) edge014
lemma group029_030 : Plane.Sweep system tests (Passed indicator .falls system tests) patch029 patch030 :=
  Plane.Sweep.join cell029 cell030 (by unfold Patch.touches;decide +kernel) edge029
lemma group031_032 : Plane.Sweep system tests (Passed indicator .falls system tests) patch031 patch032 :=
  Plane.Sweep.join cell031 cell032 (by unfold Patch.touches;decide +kernel) edge031
lemma group029_032 : Plane.Sweep system tests (Passed indicator .falls system tests) patch029 patch032 :=
  Plane.Sweep.join group029_030 group031_032 (by unfold Patch.touches;decide +kernel) edge030
lemma group033_034 : Plane.Sweep system tests (Passed indicator .falls system tests) patch033 patch034 :=
  Plane.Sweep.join cell033 cell034 (by unfold Patch.touches;decide +kernel) edge033
lemma group035_036 : Plane.Sweep system tests (Passed indicator .falls system tests) patch035 patch036 :=
  Plane.Sweep.join cell035 cell036 (by unfold Patch.touches;decide +kernel) edge035
lemma group033_036 : Plane.Sweep system tests (Passed indicator .falls system tests) patch033 patch036 :=
  Plane.Sweep.join group033_034 group035_036 (by unfold Patch.touches;decide +kernel) edge034
lemma group029_036 : Plane.Sweep system tests (Passed indicator .falls system tests) patch029 patch036 :=
  Plane.Sweep.join group029_032 group033_036 (by unfold Patch.touches;decide +kernel) edge032
lemma group037_038 : Plane.Sweep system tests (Passed indicator .falls system tests) patch037 patch038 :=
  Plane.Sweep.join cell037 cell038 (by unfold Patch.touches;decide +kernel) edge037
lemma group039_040 : Plane.Sweep system tests (Passed indicator .falls system tests) patch039 patch040 :=
  Plane.Sweep.join cell039 cell040 (by unfold Patch.touches;decide +kernel) edge039
lemma group037_040 : Plane.Sweep system tests (Passed indicator .falls system tests) patch037 patch040 :=
  Plane.Sweep.join group037_038 group039_040 (by unfold Patch.touches;decide +kernel) edge038
lemma group041_042 : Plane.Sweep system tests (Passed indicator .falls system tests) patch041 patch042 :=
  Plane.Sweep.join cell041 cell042 (by unfold Patch.touches;decide +kernel) edge041
lemma group041_043 : Plane.Sweep system tests (Passed indicator .falls system tests) patch041 patch043 :=
  Plane.Sweep.join group041_042 cell043 (by unfold Patch.touches;decide +kernel) edge042
lemma group037_043 : Plane.Sweep system tests (Passed indicator .falls system tests) patch037 patch043 :=
  Plane.Sweep.join group037_040 group041_043 (by unfold Patch.touches;decide +kernel) edge040
lemma group029_043 : Plane.Sweep system tests (Passed indicator .falls system tests) patch029 patch043 :=
  Plane.Sweep.join group029_036 group037_043 (by unfold Patch.touches;decide +kernel) edge036
lemma group044_045 : Plane.Sweep system tests (Passed indicator .falls system tests) patch044 patch045 :=
  Plane.Sweep.join cell044 cell045 (by unfold Patch.touches;decide +kernel) edge044
lemma group046_047 : Plane.Sweep system tests (Passed indicator .falls system tests) patch046 patch047 :=
  Plane.Sweep.join cell046 cell047 (by unfold Patch.touches;decide +kernel) edge046
lemma group044_047 : Plane.Sweep system tests (Passed indicator .falls system tests) patch044 patch047 :=
  Plane.Sweep.join group044_045 group046_047 (by unfold Patch.touches;decide +kernel) edge045
lemma group048_049 : Plane.Sweep system tests (Passed indicator .falls system tests) patch048 patch049 :=
  Plane.Sweep.join cell048 cell049 (by unfold Patch.touches;decide +kernel) edge048
lemma group048_050 : Plane.Sweep system tests (Passed indicator .falls system tests) patch048 patch050 :=
  Plane.Sweep.join group048_049 cell050 (by unfold Patch.touches;decide +kernel) edge049
lemma group044_050 : Plane.Sweep system tests (Passed indicator .falls system tests) patch044 patch050 :=
  Plane.Sweep.join group044_047 group048_050 (by unfold Patch.touches;decide +kernel) edge047
lemma group051_052 : Plane.Sweep system tests (Passed indicator .falls system tests) patch051 patch052 :=
  Plane.Sweep.join cell051 cell052 (by unfold Patch.touches;decide +kernel) edge051
lemma group053_054 : Plane.Sweep system tests (Passed indicator .falls system tests) patch053 patch054 :=
  Plane.Sweep.join cell053 cell054 (by unfold Patch.touches;decide +kernel) edge053
lemma group051_054 : Plane.Sweep system tests (Passed indicator .falls system tests) patch051 patch054 :=
  Plane.Sweep.join group051_052 group053_054 (by unfold Patch.touches;decide +kernel) edge052
lemma group055_056 : Plane.Sweep system tests (Passed indicator .falls system tests) patch055 patch056 :=
  Plane.Sweep.join cell055 cell056 (by unfold Patch.touches;decide +kernel) edge055
lemma group055_057 : Plane.Sweep system tests (Passed indicator .falls system tests) patch055 patch057 :=
  Plane.Sweep.join group055_056 cell057 (by unfold Patch.touches;decide +kernel) edge056
lemma group051_057 : Plane.Sweep system tests (Passed indicator .falls system tests) patch051 patch057 :=
  Plane.Sweep.join group051_054 group055_057 (by unfold Patch.touches;decide +kernel) edge054
lemma group044_057 : Plane.Sweep system tests (Passed indicator .falls system tests) patch044 patch057 :=
  Plane.Sweep.join group044_050 group051_057 (by unfold Patch.touches;decide +kernel) edge050
lemma group029_057 : Plane.Sweep system tests (Passed indicator .falls system tests) patch029 patch057 :=
  Plane.Sweep.join group029_043 group044_057 (by unfold Patch.touches;decide +kernel) edge043
lemma group000_057 : Plane.Sweep system tests (Passed indicator .falls system tests) patch000 patch057 :=
  Plane.Sweep.join group000_028 group029_057 (by unfold Patch.touches;decide +kernel) edge028
theorem all {s : ℝ} (hs : s∈Set.Icc (3694/16384:ℝ) (6390/16384)) :
    DifferentiableAt ℝ (evaluate path indicator) s ∧ Test.fact (evaluate path indicator) s .falls := by
  have h := regular hs
  rw [← first,← last] at hs
  exact group000_057.transfer part000_057 hs path h rfl
end PL01.Family.TwoQuery.Slate.Profit.Beta

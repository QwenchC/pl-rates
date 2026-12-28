import Papers.HazelSweep
import Papers.CedarGPath
import Papers.HazelG000
import Papers.HazelG001
import Papers.HazelG002
import Papers.HazelG003
import Papers.HazelG004
import Papers.HazelG005
import Papers.HazelG006
import Papers.HazelG007
import Papers.HazelG008
import Papers.HazelG009
import Papers.HazelG010
import Papers.HazelG011
import Papers.HazelG012
import Papers.HazelG013
import Papers.HazelG014
import Papers.HazelG015
import Papers.HazelG016
import Papers.HazelG017
import Papers.HazelG018
import Papers.HazelG019
import Papers.HazelG020
import Papers.HazelG021
import Papers.HazelG022
import Papers.HazelG023
import Papers.HazelG024
import Papers.HazelG025
import Papers.HazelG026
import Papers.HazelG027
import Papers.HazelG028
import Papers.HazelG029
import Papers.HazelG030
import Papers.HazelG031
import Papers.HazelG032
import Papers.HazelG033
import Papers.HazelG034
import Papers.HazelG035
import Papers.HazelG036
import Papers.HazelG037
import Papers.HazelG038
import Papers.HazelG039
import Papers.HazelG040
import Papers.HazelG041
import Papers.HazelG042
import Papers.HazelG043
import Papers.HazelG044
import Papers.HazelG045
import Papers.HazelG046
import Papers.HazelG047
import Papers.HazelG048
import Papers.HazelG049
import Papers.HazelG050
import Papers.HazelG051
import Papers.HazelG052
import Papers.HazelG053
import Papers.HazelG054
import Papers.HazelG055
import Papers.HazelG056
import Papers.HazelG057
import Papers.HazelG058
import Papers.HazelG059
import Papers.HazelG060
import Papers.HazelG061
import Papers.HazelG062
import Papers.HazelG063
import Papers.HazelG064
import Papers.HazelG065
import Papers.HazelG066
import Papers.HazelG067
import Papers.HazelG068
import Papers.HazelG069
import Papers.HazelG070
import Papers.HazelG071
import Papers.HazelG072
import Papers.HazelG073
import Papers.HazelG074
import Papers.HazelG075
import Papers.HazelG076
import Papers.HazelG077
import Papers.HazelG078
import Papers.HazelG079
import Papers.HazelG080
import Papers.HazelG081
import Papers.HazelG082
import Papers.HazelG083
import Papers.HazelG084
import Papers.HazelG085
import Papers.HazelG086
import Papers.HazelG087
import Papers.HazelG088
import Papers.HazelG089
import Papers.HazelG090
import Papers.HazelG091
import Papers.HazelG092
import Papers.HazelG093
import Papers.HazelG094
import Papers.HazelG095
import Papers.HazelG096
import Papers.HazelG097
import Papers.HazelG098
import Papers.HazelG099
import Papers.HazelG100
import Papers.HazelG101
import Papers.HazelG102
import Papers.HazelG103
import Papers.HazelG104
namespace PL01.Family.TwoQuery.Slate.Gamma
open Plane
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
def HasRoutes (e : ℝ) (v : Point cfg) :=
  (lawG1R.okay (args e v) ∧ lawG0L.okay (args e v)) ∨
  (lawG2R.okay (args e v) ∧ lawG0L.okay (args e v)) ∨
  (lawG3R.okay (args e v) ∧ lawG0L.okay (args e v))
lemma cell000 : Sweep system tests HasRoutes patch000 patch000 := by
  apply Sweep.cell checked000
  intro s hs
  exact Or.inl (⟨resolve checked000 verifiedG1R_G000 s hs,
    resolve checked000 verifiedG0L_G000 s hs⟩)
lemma cell001 : Sweep system tests HasRoutes patch001 patch001 := by
  apply Sweep.cell checked001
  intro s hs
  exact Or.inl (⟨resolve checked001 verifiedG1R_G001 s hs,
    resolve checked001 verifiedG0L_G001 s hs⟩)
lemma cell002 : Sweep system tests HasRoutes patch002 patch002 := by
  apply Sweep.cell checked002
  intro s hs
  exact Or.inl (⟨resolve checked002 verifiedG1R_G002 s hs,
    resolve checked002 verifiedG0L_G002 s hs⟩)
lemma cell003 : Sweep system tests HasRoutes patch003 patch003 := by
  apply Sweep.cell checked003
  intro s hs
  exact Or.inl (⟨resolve checked003 verifiedG1R_G003 s hs,
    resolve checked003 verifiedG0L_G003 s hs⟩)
lemma cell004 : Sweep system tests HasRoutes patch004 patch004 := by
  apply Sweep.cell checked004
  intro s hs
  exact Or.inl (⟨resolve checked004 verifiedG1R_G004 s hs,
    resolve checked004 verifiedG0L_G004 s hs⟩)
lemma cell005 : Sweep system tests HasRoutes patch005 patch005 := by
  apply Sweep.cell checked005
  intro s hs
  exact Or.inl (⟨resolve checked005 verifiedG1R_G005 s hs,
    resolve checked005 verifiedG0L_G005 s hs⟩)
lemma cell006 : Sweep system tests HasRoutes patch006 patch006 := by
  apply Sweep.cell checked006
  intro s hs
  exact Or.inl (⟨resolve checked006 verifiedG1R_G006 s hs,
    resolve checked006 verifiedG0L_G006 s hs⟩)
lemma cell007 : Sweep system tests HasRoutes patch007 patch007 := by
  apply Sweep.cell checked007
  intro s hs
  exact Or.inl (⟨resolve checked007 verifiedG1R_G007 s hs,
    resolve checked007 verifiedG0L_G007 s hs⟩)
lemma cell008 : Sweep system tests HasRoutes patch008 patch008 := by
  apply Sweep.cell checked008
  intro s hs
  exact Or.inl (⟨resolve checked008 verifiedG1R_G008 s hs,
    resolve checked008 verifiedG0L_G008 s hs⟩)
lemma cell009 : Sweep system tests HasRoutes patch009 patch009 := by
  apply Sweep.cell checked009
  intro s hs
  exact Or.inl (⟨resolve checked009 verifiedG1R_G009 s hs,
    resolve checked009 verifiedG0L_G009 s hs⟩)
lemma cell010 : Sweep system tests HasRoutes patch010 patch010 := by
  apply Sweep.cell checked010
  intro s hs
  exact Or.inl (⟨resolve checked010 verifiedG1R_G010 s hs,
    resolve checked010 verifiedG0L_G010 s hs⟩)
lemma cell011 : Sweep system tests HasRoutes patch011 patch011 := by
  apply Sweep.cell checked011
  intro s hs
  exact Or.inl (⟨resolve checked011 verifiedG1R_G011 s hs,
    resolve checked011 verifiedG0L_G011 s hs⟩)
lemma cell012 : Sweep system tests HasRoutes patch012 patch012 := by
  apply Sweep.cell checked012
  intro s hs
  exact Or.inl (⟨resolve checked012 verifiedG1R_G012 s hs,
    resolve checked012 verifiedG0L_G012 s hs⟩)
lemma cell013 : Sweep system tests HasRoutes patch013 patch013 := by
  apply Sweep.cell checked013
  intro s hs
  exact Or.inl (⟨resolve checked013 verifiedG1R_G013 s hs,
    resolve checked013 verifiedG0L_G013 s hs⟩)
lemma cell014 : Sweep system tests HasRoutes patch014 patch014 := by
  apply Sweep.cell checked014
  intro s hs
  exact Or.inl (⟨resolve checked014 verifiedG1R_G014 s hs,
    resolve checked014 verifiedG0L_G014 s hs⟩)
lemma cell015 : Sweep system tests HasRoutes patch015 patch015 := by
  apply Sweep.cell checked015
  intro s hs
  exact Or.inl (⟨resolve checked015 verifiedG1R_G015 s hs,
    resolve checked015 verifiedG0L_G015 s hs⟩)
lemma cell016 : Sweep system tests HasRoutes patch016 patch016 := by
  apply Sweep.cell checked016
  intro s hs
  exact Or.inl (⟨resolve checked016 verifiedG1R_G016 s hs,
    resolve checked016 verifiedG0L_G016 s hs⟩)
lemma cell017 : Sweep system tests HasRoutes patch017 patch017 := by
  apply Sweep.cell checked017
  intro s hs
  exact Or.inl (⟨resolve checked017 verifiedG1R_G017 s hs,
    resolve checked017 verifiedG0L_G017 s hs⟩)
lemma cell018 : Sweep system tests HasRoutes patch018 patch018 := by
  apply Sweep.cell checked018
  intro s hs
  exact Or.inl (⟨resolve checked018 verifiedG1R_G018 s hs,
    resolve checked018 verifiedG0L_G018 s hs⟩)
lemma cell019 : Sweep system tests HasRoutes patch019 patch019 := by
  apply Sweep.cell checked019
  intro s hs
  exact Or.inl (⟨resolve checked019 verifiedG1R_G019 s hs,
    resolve checked019 verifiedG0L_G019 s hs⟩)
lemma cell020 : Sweep system tests HasRoutes patch020 patch020 := by
  apply Sweep.cell checked020
  intro s hs
  exact Or.inl (⟨resolve checked020 verifiedG1R_G020 s hs,
    resolve checked020 verifiedG0L_G020 s hs⟩)
lemma cell021 : Sweep system tests HasRoutes patch021 patch021 := by
  apply Sweep.cell checked021
  intro s hs
  exact Or.inl (⟨resolve checked021 verifiedG1R_G021 s hs,
    resolve checked021 verifiedG0L_G021 s hs⟩)
lemma cell022 : Sweep system tests HasRoutes patch022 patch022 := by
  apply Sweep.cell checked022
  intro s hs
  exact Or.inl (⟨resolve checked022 verifiedG1R_G022 s hs,
    resolve checked022 verifiedG0L_G022 s hs⟩)
lemma cell023 : Sweep system tests HasRoutes patch023 patch023 := by
  apply Sweep.cell checked023
  intro s hs
  exact Or.inl (⟨resolve checked023 verifiedG1R_G023 s hs,
    resolve checked023 verifiedG0L_G023 s hs⟩)
lemma cell024 : Sweep system tests HasRoutes patch024 patch024 := by
  apply Sweep.cell checked024
  intro s hs
  exact Or.inl (⟨resolve checked024 verifiedG1R_G024 s hs,
    resolve checked024 verifiedG0L_G024 s hs⟩)
lemma cell025 : Sweep system tests HasRoutes patch025 patch025 := by
  apply Sweep.cell checked025
  intro s hs
  exact Or.inl (⟨resolve checked025 verifiedG1R_G025 s hs,
    resolve checked025 verifiedG0L_G025 s hs⟩)
lemma cell026 : Sweep system tests HasRoutes patch026 patch026 := by
  apply Sweep.cell checked026
  intro s hs
  exact Or.inl (⟨resolve checked026 verifiedG1R_G026 s hs,
    resolve checked026 verifiedG0L_G026 s hs⟩)
lemma cell027 : Sweep system tests HasRoutes patch027 patch027 := by
  apply Sweep.cell checked027
  intro s hs
  exact Or.inl (⟨resolve checked027 verifiedG1R_G027 s hs,
    resolve checked027 verifiedG0L_G027 s hs⟩)
lemma cell028 : Sweep system tests HasRoutes patch028 patch028 := by
  apply Sweep.cell checked028
  intro s hs
  exact Or.inl (⟨resolve checked028 verifiedG1R_G028 s hs,
    resolve checked028 verifiedG0L_G028 s hs⟩)
lemma cell029 : Sweep system tests HasRoutes patch029 patch029 := by
  apply Sweep.cell checked029
  intro s hs
  exact Or.inl (⟨resolve checked029 verifiedG1R_G029 s hs,
    resolve checked029 verifiedG0L_G029 s hs⟩)
lemma cell030 : Sweep system tests HasRoutes patch030 patch030 := by
  apply Sweep.cell checked030
  intro s hs
  exact Or.inl (⟨resolve checked030 verifiedG1R_G030 s hs,
    resolve checked030 verifiedG0L_G030 s hs⟩)
lemma cell031 : Sweep system tests HasRoutes patch031 patch031 := by
  apply Sweep.cell checked031
  intro s hs
  exact Or.inl (⟨resolve checked031 verifiedG1R_G031 s hs,
    resolve checked031 verifiedG0L_G031 s hs⟩)
lemma cell032 : Sweep system tests HasRoutes patch032 patch032 := by
  apply Sweep.cell checked032
  intro s hs
  exact Or.inl (⟨resolve checked032 verifiedG1R_G032 s hs,
    resolve checked032 verifiedG0L_G032 s hs⟩)
lemma cell033 : Sweep system tests HasRoutes patch033 patch033 := by
  apply Sweep.cell checked033
  intro s hs
  exact Or.inl (⟨resolve checked033 verifiedG1R_G033 s hs,
    resolve checked033 verifiedG0L_G033 s hs⟩)
lemma cell034 : Sweep system tests HasRoutes patch034 patch034 := by
  apply Sweep.cell checked034
  intro s hs
  exact Or.inl (⟨resolve checked034 verifiedG1R_G034 s hs,
    resolve checked034 verifiedG0L_G034 s hs⟩)
lemma cell035 : Sweep system tests HasRoutes patch035 patch035 := by
  apply Sweep.cell checked035
  intro s hs
  exact Or.inl (⟨resolve checked035 verifiedG1R_G035 s hs,
    resolve checked035 verifiedG0L_G035 s hs⟩)
lemma cell036 : Sweep system tests HasRoutes patch036 patch036 := by
  apply Sweep.cell checked036
  intro s hs
  exact Or.inl (⟨resolve checked036 verifiedG1R_G036 s hs,
    resolve checked036 verifiedG0L_G036 s hs⟩)
lemma cell037 : Sweep system tests HasRoutes patch037 patch037 := by
  apply Sweep.cell checked037
  intro s hs
  exact Or.inl (⟨resolve checked037 verifiedG1R_G037 s hs,
    resolve checked037 verifiedG0L_G037 s hs⟩)
lemma cell038 : Sweep system tests HasRoutes patch038 patch038 := by
  apply Sweep.cell checked038
  intro s hs
  exact Or.inl (⟨resolve checked038 verifiedG1R_G038 s hs,
    resolve checked038 verifiedG0L_G038 s hs⟩)
lemma cell039 : Sweep system tests HasRoutes patch039 patch039 := by
  apply Sweep.cell checked039
  intro s hs
  exact Or.inl (⟨resolve checked039 verifiedG1R_G039 s hs,
    resolve checked039 verifiedG0L_G039 s hs⟩)
lemma cell040 : Sweep system tests HasRoutes patch040 patch040 := by
  apply Sweep.cell checked040
  intro s hs
  exact Or.inl (⟨resolve checked040 verifiedG1R_G040 s hs,
    resolve checked040 verifiedG0L_G040 s hs⟩)
lemma cell041 : Sweep system tests HasRoutes patch041 patch041 := by
  apply Sweep.cell checked041
  intro s hs
  exact Or.inl (⟨resolve checked041 verifiedG1R_G041 s hs,
    resolve checked041 verifiedG0L_G041 s hs⟩)
lemma cell042 : Sweep system tests HasRoutes patch042 patch042 := by
  apply Sweep.cell checked042
  intro s hs
  exact Or.inl (⟨resolve checked042 verifiedG1R_G042 s hs,
    resolve checked042 verifiedG0L_G042 s hs⟩)
lemma cell043 : Sweep system tests HasRoutes patch043 patch043 := by
  apply Sweep.cell checked043
  intro s hs
  exact Or.inl (⟨resolve checked043 verifiedG1R_G043 s hs,
    resolve checked043 verifiedG0L_G043 s hs⟩)
lemma cell044 : Sweep system tests HasRoutes patch044 patch044 := by
  apply Sweep.cell checked044
  intro s hs
  exact Or.inl (⟨resolve checked044 verifiedG1R_G044 s hs,
    resolve checked044 verifiedG0L_G044 s hs⟩)
lemma cell045 : Sweep system tests HasRoutes patch045 patch045 := by
  apply Sweep.cell checked045
  intro s hs
  exact Or.inl (⟨resolve checked045 verifiedG1R_G045 s hs,
    resolve checked045 verifiedG0L_G045 s hs⟩)
lemma cell046 : Sweep system tests HasRoutes patch046 patch046 := by
  apply Sweep.cell checked046
  intro s hs
  exact Or.inl (⟨resolve checked046 verifiedG1R_G046 s hs,
    resolve checked046 verifiedG0L_G046 s hs⟩)
lemma cell047 : Sweep system tests HasRoutes patch047 patch047 := by
  apply Sweep.cell checked047
  intro s hs
  exact Or.inl (⟨resolve checked047 verifiedG1R_G047 s hs,
    resolve checked047 verifiedG0L_G047 s hs⟩)
lemma cell048 : Sweep system tests HasRoutes patch048 patch048 := by
  apply Sweep.cell checked048
  intro s hs
  exact Or.inl (⟨resolve checked048 verifiedG1R_G048 s hs,
    resolve checked048 verifiedG0L_G048 s hs⟩)
lemma cell049 : Sweep system tests HasRoutes patch049 patch049 := by
  apply Sweep.cell checked049
  intro s hs
  exact Or.inl (⟨resolve checked049 verifiedG1R_G049 s hs,
    resolve checked049 verifiedG0L_G049 s hs⟩)
lemma cell050 : Sweep system tests HasRoutes patch050 patch050 := by
  apply Sweep.cell checked050
  intro s hs
  exact Or.inl (⟨resolve checked050 verifiedG1R_G050 s hs,
    resolve checked050 verifiedG0L_G050 s hs⟩)
lemma cell051 : Sweep system tests HasRoutes patch051 patch051 := by
  apply Sweep.cell checked051
  intro s hs
  exact Or.inl (⟨resolve checked051 verifiedG1R_G051 s hs,
    resolve checked051 verifiedG0L_G051 s hs⟩)
lemma cell052 : Sweep system tests HasRoutes patch052 patch052 := by
  apply Sweep.cell checked052
  intro s hs
  exact Or.inl (⟨resolve checked052 verifiedG1R_G052 s hs,
    resolve checked052 verifiedG0L_G052 s hs⟩)
lemma cell053 : Sweep system tests HasRoutes patch053 patch053 := by
  apply Sweep.cell checked053
  intro s hs
  exact Or.inl (⟨resolve checked053 verifiedG1R_G053 s hs,
    resolve checked053 verifiedG0L_G053 s hs⟩)
lemma cell054 : Sweep system tests HasRoutes patch054 patch054 := by
  apply Sweep.cell checked054
  intro s hs
  exact Or.inl (⟨resolve checked054 verifiedG1R_G054 s hs,
    resolve checked054 verifiedG0L_G054 s hs⟩)
lemma cell055 : Sweep system tests HasRoutes patch055 patch055 := by
  apply Sweep.cell checked055
  intro s hs
  exact Or.inl (⟨resolve checked055 verifiedG1R_G055 s hs,
    resolve checked055 verifiedG0L_G055 s hs⟩)
lemma cell056 : Sweep system tests HasRoutes patch056 patch056 := by
  apply Sweep.cell checked056
  intro s hs
  exact Or.inl (⟨resolve checked056 verifiedG1R_G056 s hs,
    resolve checked056 verifiedG0L_G056 s hs⟩)
lemma cell057 : Sweep system tests HasRoutes patch057 patch057 := by
  apply Sweep.cell checked057
  intro s hs
  exact Or.inl (⟨resolve checked057 verifiedG1R_G057 s hs,
    resolve checked057 verifiedG0L_G057 s hs⟩)
lemma cell058 : Sweep system tests HasRoutes patch058 patch058 := by
  apply Sweep.cell checked058
  intro s hs
  exact Or.inl (⟨resolve checked058 verifiedG1R_G058 s hs,
    resolve checked058 verifiedG0L_G058 s hs⟩)
lemma cell059 : Sweep system tests HasRoutes patch059 patch059 := by
  apply Sweep.cell checked059
  intro s hs
  exact Or.inl (⟨resolve checked059 verifiedG1R_G059 s hs,
    resolve checked059 verifiedG0L_G059 s hs⟩)
lemma cell060 : Sweep system tests HasRoutes patch060 patch060 := by
  apply Sweep.cell checked060
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked060 verifiedG2R_G060 s hs,
    resolve checked060 verifiedG0L_G060 s hs⟩))
lemma cell061 : Sweep system tests HasRoutes patch061 patch061 := by
  apply Sweep.cell checked061
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked061 verifiedG2R_G061 s hs,
    resolve checked061 verifiedG0L_G061 s hs⟩))
lemma cell062 : Sweep system tests HasRoutes patch062 patch062 := by
  apply Sweep.cell checked062
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked062 verifiedG2R_G062 s hs,
    resolve checked062 verifiedG0L_G062 s hs⟩))
lemma cell063 : Sweep system tests HasRoutes patch063 patch063 := by
  apply Sweep.cell checked063
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked063 verifiedG2R_G063 s hs,
    resolve checked063 verifiedG0L_G063 s hs⟩))
lemma cell064 : Sweep system tests HasRoutes patch064 patch064 := by
  apply Sweep.cell checked064
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked064 verifiedG2R_G064 s hs,
    resolve checked064 verifiedG0L_G064 s hs⟩))
lemma cell065 : Sweep system tests HasRoutes patch065 patch065 := by
  apply Sweep.cell checked065
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked065 verifiedG2R_G065 s hs,
    resolve checked065 verifiedG0L_G065 s hs⟩))
lemma cell066 : Sweep system tests HasRoutes patch066 patch066 := by
  apply Sweep.cell checked066
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked066 verifiedG2R_G066 s hs,
    resolve checked066 verifiedG0L_G066 s hs⟩))
lemma cell067 : Sweep system tests HasRoutes patch067 patch067 := by
  apply Sweep.cell checked067
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked067 verifiedG2R_G067 s hs,
    resolve checked067 verifiedG0L_G067 s hs⟩))
lemma cell068 : Sweep system tests HasRoutes patch068 patch068 := by
  apply Sweep.cell checked068
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked068 verifiedG2R_G068 s hs,
    resolve checked068 verifiedG0L_G068 s hs⟩))
lemma cell069 : Sweep system tests HasRoutes patch069 patch069 := by
  apply Sweep.cell checked069
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked069 verifiedG2R_G069 s hs,
    resolve checked069 verifiedG0L_G069 s hs⟩))
lemma cell070 : Sweep system tests HasRoutes patch070 patch070 := by
  apply Sweep.cell checked070
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked070 verifiedG2R_G070 s hs,
    resolve checked070 verifiedG0L_G070 s hs⟩))
lemma cell071 : Sweep system tests HasRoutes patch071 patch071 := by
  apply Sweep.cell checked071
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked071 verifiedG2R_G071 s hs,
    resolve checked071 verifiedG0L_G071 s hs⟩))
lemma cell072 : Sweep system tests HasRoutes patch072 patch072 := by
  apply Sweep.cell checked072
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked072 verifiedG2R_G072 s hs,
    resolve checked072 verifiedG0L_G072 s hs⟩))
lemma cell073 : Sweep system tests HasRoutes patch073 patch073 := by
  apply Sweep.cell checked073
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked073 verifiedG2R_G073 s hs,
    resolve checked073 verifiedG0L_G073 s hs⟩))
lemma cell074 : Sweep system tests HasRoutes patch074 patch074 := by
  apply Sweep.cell checked074
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked074 verifiedG2R_G074 s hs,
    resolve checked074 verifiedG0L_G074 s hs⟩))
lemma cell075 : Sweep system tests HasRoutes patch075 patch075 := by
  apply Sweep.cell checked075
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked075 verifiedG2R_G075 s hs,
    resolve checked075 verifiedG0L_G075 s hs⟩))
lemma cell076 : Sweep system tests HasRoutes patch076 patch076 := by
  apply Sweep.cell checked076
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked076 verifiedG2R_G076 s hs,
    resolve checked076 verifiedG0L_G076 s hs⟩))
lemma cell077 : Sweep system tests HasRoutes patch077 patch077 := by
  apply Sweep.cell checked077
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked077 verifiedG2R_G077 s hs,
    resolve checked077 verifiedG0L_G077 s hs⟩))
lemma cell078 : Sweep system tests HasRoutes patch078 patch078 := by
  apply Sweep.cell checked078
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked078 verifiedG2R_G078 s hs,
    resolve checked078 verifiedG0L_G078 s hs⟩))
lemma cell079 : Sweep system tests HasRoutes patch079 patch079 := by
  apply Sweep.cell checked079
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked079 verifiedG2R_G079 s hs,
    resolve checked079 verifiedG0L_G079 s hs⟩))
lemma cell080 : Sweep system tests HasRoutes patch080 patch080 := by
  apply Sweep.cell checked080
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked080 verifiedG2R_G080 s hs,
    resolve checked080 verifiedG0L_G080 s hs⟩))
lemma cell081 : Sweep system tests HasRoutes patch081 patch081 := by
  apply Sweep.cell checked081
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked081 verifiedG2R_G081 s hs,
    resolve checked081 verifiedG0L_G081 s hs⟩))
lemma cell082 : Sweep system tests HasRoutes patch082 patch082 := by
  apply Sweep.cell checked082
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked082 verifiedG2R_G082 s hs,
    resolve checked082 verifiedG0L_G082 s hs⟩))
lemma cell083 : Sweep system tests HasRoutes patch083 patch083 := by
  apply Sweep.cell checked083
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked083 verifiedG2R_G083 s hs,
    resolve checked083 verifiedG0L_G083 s hs⟩))
lemma cell084 : Sweep system tests HasRoutes patch084 patch084 := by
  apply Sweep.cell checked084
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked084 verifiedG2R_G084 s hs,
    resolve checked084 verifiedG0L_G084 s hs⟩))
lemma cell085 : Sweep system tests HasRoutes patch085 patch085 := by
  apply Sweep.cell checked085
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked085 verifiedG2R_G085 s hs,
    resolve checked085 verifiedG0L_G085 s hs⟩))
lemma cell086 : Sweep system tests HasRoutes patch086 patch086 := by
  apply Sweep.cell checked086
  intro s hs
  exact Or.inr (Or.inl (⟨resolve checked086 verifiedG2R_G086 s hs,
    resolve checked086 verifiedG0L_G086 s hs⟩))
lemma cell087 : Sweep system tests HasRoutes patch087 patch087 := by
  apply Sweep.cell checked087
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked087 verifiedG3R_G087 s hs,
    resolve checked087 verifiedG0L_G087 s hs⟩))
lemma cell088 : Sweep system tests HasRoutes patch088 patch088 := by
  apply Sweep.cell checked088
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked088 verifiedG3R_G088 s hs,
    resolve checked088 verifiedG0L_G088 s hs⟩))
lemma cell089 : Sweep system tests HasRoutes patch089 patch089 := by
  apply Sweep.cell checked089
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked089 verifiedG3R_G089 s hs,
    resolve checked089 verifiedG0L_G089 s hs⟩))
lemma cell090 : Sweep system tests HasRoutes patch090 patch090 := by
  apply Sweep.cell checked090
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked090 verifiedG3R_G090 s hs,
    resolve checked090 verifiedG0L_G090 s hs⟩))
lemma cell091 : Sweep system tests HasRoutes patch091 patch091 := by
  apply Sweep.cell checked091
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked091 verifiedG3R_G091 s hs,
    resolve checked091 verifiedG0L_G091 s hs⟩))
lemma cell092 : Sweep system tests HasRoutes patch092 patch092 := by
  apply Sweep.cell checked092
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked092 verifiedG3R_G092 s hs,
    resolve checked092 verifiedG0L_G092 s hs⟩))
lemma cell093 : Sweep system tests HasRoutes patch093 patch093 := by
  apply Sweep.cell checked093
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked093 verifiedG3R_G093 s hs,
    resolve checked093 verifiedG0L_G093 s hs⟩))
lemma cell094 : Sweep system tests HasRoutes patch094 patch094 := by
  apply Sweep.cell checked094
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked094 verifiedG3R_G094 s hs,
    resolve checked094 verifiedG0L_G094 s hs⟩))
lemma cell095 : Sweep system tests HasRoutes patch095 patch095 := by
  apply Sweep.cell checked095
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked095 verifiedG3R_G095 s hs,
    resolve checked095 verifiedG0L_G095 s hs⟩))
lemma cell096 : Sweep system tests HasRoutes patch096 patch096 := by
  apply Sweep.cell checked096
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked096 verifiedG3R_G096 s hs,
    resolve checked096 verifiedG0L_G096 s hs⟩))
lemma cell097 : Sweep system tests HasRoutes patch097 patch097 := by
  apply Sweep.cell checked097
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked097 verifiedG3R_G097 s hs,
    resolve checked097 verifiedG0L_G097 s hs⟩))
lemma cell098 : Sweep system tests HasRoutes patch098 patch098 := by
  apply Sweep.cell checked098
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked098 verifiedG3R_G098 s hs,
    resolve checked098 verifiedG0L_G098 s hs⟩))
lemma cell099 : Sweep system tests HasRoutes patch099 patch099 := by
  apply Sweep.cell checked099
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked099 verifiedG3R_G099 s hs,
    resolve checked099 verifiedG0L_G099 s hs⟩))
lemma cell100 : Sweep system tests HasRoutes patch100 patch100 := by
  apply Sweep.cell checked100
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked100 verifiedG3R_G100 s hs,
    resolve checked100 verifiedG0L_G100 s hs⟩))
lemma cell101 : Sweep system tests HasRoutes patch101 patch101 := by
  apply Sweep.cell checked101
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked101 verifiedG3R_G101 s hs,
    resolve checked101 verifiedG0L_G101 s hs⟩))
lemma cell102 : Sweep system tests HasRoutes patch102 patch102 := by
  apply Sweep.cell checked102
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked102 verifiedG3R_G102 s hs,
    resolve checked102 verifiedG0L_G102 s hs⟩))
lemma cell103 : Sweep system tests HasRoutes patch103 patch103 := by
  apply Sweep.cell checked103
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked103 verifiedG3R_G103 s hs,
    resolve checked103 verifiedG0L_G103 s hs⟩))
lemma cell104 : Sweep system tests HasRoutes patch104 patch104 := by
  apply Sweep.cell checked104
  intro s hs
  exact Or.inr (Or.inr (⟨resolve checked104 verifiedG3R_G104 s hs,
    resolve checked104 verifiedG0L_G104 s hs⟩))
lemma flow000_001 : Sweep system tests HasRoutes patch000 patch001 :=
  Sweep.join cell000 cell001 (by unfold Patch.touches;decide +kernel) edge000
lemma flow002_003 : Sweep system tests HasRoutes patch002 patch003 :=
  Sweep.join cell002 cell003 (by unfold Patch.touches;decide +kernel) edge002
lemma flow000_003 : Sweep system tests HasRoutes patch000 patch003 :=
  Sweep.join flow000_001 flow002_003 (by unfold Patch.touches;decide +kernel) edge001
lemma flow004_005 : Sweep system tests HasRoutes patch004 patch005 :=
  Sweep.join cell004 cell005 (by unfold Patch.touches;decide +kernel) edge004
lemma flow004_006 : Sweep system tests HasRoutes patch004 patch006 :=
  Sweep.join flow004_005 cell006 (by unfold Patch.touches;decide +kernel) edge005
lemma flow000_006 : Sweep system tests HasRoutes patch000 patch006 :=
  Sweep.join flow000_003 flow004_006 (by unfold Patch.touches;decide +kernel) edge003
lemma flow007_008 : Sweep system tests HasRoutes patch007 patch008 :=
  Sweep.join cell007 cell008 (by unfold Patch.touches;decide +kernel) edge007
lemma flow009_010 : Sweep system tests HasRoutes patch009 patch010 :=
  Sweep.join cell009 cell010 (by unfold Patch.touches;decide +kernel) edge009
lemma flow007_010 : Sweep system tests HasRoutes patch007 patch010 :=
  Sweep.join flow007_008 flow009_010 (by unfold Patch.touches;decide +kernel) edge008
lemma flow011_012 : Sweep system tests HasRoutes patch011 patch012 :=
  Sweep.join cell011 cell012 (by unfold Patch.touches;decide +kernel) edge011
lemma flow011_013 : Sweep system tests HasRoutes patch011 patch013 :=
  Sweep.join flow011_012 cell013 (by unfold Patch.touches;decide +kernel) edge012
lemma flow007_013 : Sweep system tests HasRoutes patch007 patch013 :=
  Sweep.join flow007_010 flow011_013 (by unfold Patch.touches;decide +kernel) edge010
lemma flow000_013 : Sweep system tests HasRoutes patch000 patch013 :=
  Sweep.join flow000_006 flow007_013 (by unfold Patch.touches;decide +kernel) edge006
lemma flow014_015 : Sweep system tests HasRoutes patch014 patch015 :=
  Sweep.join cell014 cell015 (by unfold Patch.touches;decide +kernel) edge014
lemma flow016_017 : Sweep system tests HasRoutes patch016 patch017 :=
  Sweep.join cell016 cell017 (by unfold Patch.touches;decide +kernel) edge016
lemma flow014_017 : Sweep system tests HasRoutes patch014 patch017 :=
  Sweep.join flow014_015 flow016_017 (by unfold Patch.touches;decide +kernel) edge015
lemma flow018_019 : Sweep system tests HasRoutes patch018 patch019 :=
  Sweep.join cell018 cell019 (by unfold Patch.touches;decide +kernel) edge018
lemma flow018_020 : Sweep system tests HasRoutes patch018 patch020 :=
  Sweep.join flow018_019 cell020 (by unfold Patch.touches;decide +kernel) edge019
lemma flow014_020 : Sweep system tests HasRoutes patch014 patch020 :=
  Sweep.join flow014_017 flow018_020 (by unfold Patch.touches;decide +kernel) edge017
lemma flow021_022 : Sweep system tests HasRoutes patch021 patch022 :=
  Sweep.join cell021 cell022 (by unfold Patch.touches;decide +kernel) edge021
lemma flow021_023 : Sweep system tests HasRoutes patch021 patch023 :=
  Sweep.join flow021_022 cell023 (by unfold Patch.touches;decide +kernel) edge022
lemma flow024_025 : Sweep system tests HasRoutes patch024 patch025 :=
  Sweep.join cell024 cell025 (by unfold Patch.touches;decide +kernel) edge024
lemma flow024_026 : Sweep system tests HasRoutes patch024 patch026 :=
  Sweep.join flow024_025 cell026 (by unfold Patch.touches;decide +kernel) edge025
lemma flow021_026 : Sweep system tests HasRoutes patch021 patch026 :=
  Sweep.join flow021_023 flow024_026 (by unfold Patch.touches;decide +kernel) edge023
lemma flow014_026 : Sweep system tests HasRoutes patch014 patch026 :=
  Sweep.join flow014_020 flow021_026 (by unfold Patch.touches;decide +kernel) edge020
lemma flow000_026 : Sweep system tests HasRoutes patch000 patch026 :=
  Sweep.join flow000_013 flow014_026 (by unfold Patch.touches;decide +kernel) edge013
lemma flow027_028 : Sweep system tests HasRoutes patch027 patch028 :=
  Sweep.join cell027 cell028 (by unfold Patch.touches;decide +kernel) edge027
lemma flow029_030 : Sweep system tests HasRoutes patch029 patch030 :=
  Sweep.join cell029 cell030 (by unfold Patch.touches;decide +kernel) edge029
lemma flow027_030 : Sweep system tests HasRoutes patch027 patch030 :=
  Sweep.join flow027_028 flow029_030 (by unfold Patch.touches;decide +kernel) edge028
lemma flow031_032 : Sweep system tests HasRoutes patch031 patch032 :=
  Sweep.join cell031 cell032 (by unfold Patch.touches;decide +kernel) edge031
lemma flow031_033 : Sweep system tests HasRoutes patch031 patch033 :=
  Sweep.join flow031_032 cell033 (by unfold Patch.touches;decide +kernel) edge032
lemma flow027_033 : Sweep system tests HasRoutes patch027 patch033 :=
  Sweep.join flow027_030 flow031_033 (by unfold Patch.touches;decide +kernel) edge030
lemma flow034_035 : Sweep system tests HasRoutes patch034 patch035 :=
  Sweep.join cell034 cell035 (by unfold Patch.touches;decide +kernel) edge034
lemma flow034_036 : Sweep system tests HasRoutes patch034 patch036 :=
  Sweep.join flow034_035 cell036 (by unfold Patch.touches;decide +kernel) edge035
lemma flow037_038 : Sweep system tests HasRoutes patch037 patch038 :=
  Sweep.join cell037 cell038 (by unfold Patch.touches;decide +kernel) edge037
lemma flow037_039 : Sweep system tests HasRoutes patch037 patch039 :=
  Sweep.join flow037_038 cell039 (by unfold Patch.touches;decide +kernel) edge038
lemma flow034_039 : Sweep system tests HasRoutes patch034 patch039 :=
  Sweep.join flow034_036 flow037_039 (by unfold Patch.touches;decide +kernel) edge036
lemma flow027_039 : Sweep system tests HasRoutes patch027 patch039 :=
  Sweep.join flow027_033 flow034_039 (by unfold Patch.touches;decide +kernel) edge033
lemma flow040_041 : Sweep system tests HasRoutes patch040 patch041 :=
  Sweep.join cell040 cell041 (by unfold Patch.touches;decide +kernel) edge040
lemma flow042_043 : Sweep system tests HasRoutes patch042 patch043 :=
  Sweep.join cell042 cell043 (by unfold Patch.touches;decide +kernel) edge042
lemma flow040_043 : Sweep system tests HasRoutes patch040 patch043 :=
  Sweep.join flow040_041 flow042_043 (by unfold Patch.touches;decide +kernel) edge041
lemma flow044_045 : Sweep system tests HasRoutes patch044 patch045 :=
  Sweep.join cell044 cell045 (by unfold Patch.touches;decide +kernel) edge044
lemma flow044_046 : Sweep system tests HasRoutes patch044 patch046 :=
  Sweep.join flow044_045 cell046 (by unfold Patch.touches;decide +kernel) edge045
lemma flow040_046 : Sweep system tests HasRoutes patch040 patch046 :=
  Sweep.join flow040_043 flow044_046 (by unfold Patch.touches;decide +kernel) edge043
lemma flow047_048 : Sweep system tests HasRoutes patch047 patch048 :=
  Sweep.join cell047 cell048 (by unfold Patch.touches;decide +kernel) edge047
lemma flow047_049 : Sweep system tests HasRoutes patch047 patch049 :=
  Sweep.join flow047_048 cell049 (by unfold Patch.touches;decide +kernel) edge048
lemma flow050_051 : Sweep system tests HasRoutes patch050 patch051 :=
  Sweep.join cell050 cell051 (by unfold Patch.touches;decide +kernel) edge050
lemma flow050_052 : Sweep system tests HasRoutes patch050 patch052 :=
  Sweep.join flow050_051 cell052 (by unfold Patch.touches;decide +kernel) edge051
lemma flow047_052 : Sweep system tests HasRoutes patch047 patch052 :=
  Sweep.join flow047_049 flow050_052 (by unfold Patch.touches;decide +kernel) edge049
lemma flow040_052 : Sweep system tests HasRoutes patch040 patch052 :=
  Sweep.join flow040_046 flow047_052 (by unfold Patch.touches;decide +kernel) edge046
lemma flow027_052 : Sweep system tests HasRoutes patch027 patch052 :=
  Sweep.join flow027_039 flow040_052 (by unfold Patch.touches;decide +kernel) edge039
lemma flow000_052 : Sweep system tests HasRoutes patch000 patch052 :=
  Sweep.join flow000_026 flow027_052 (by unfold Patch.touches;decide +kernel) edge026
lemma flow053_054 : Sweep system tests HasRoutes patch053 patch054 :=
  Sweep.join cell053 cell054 (by unfold Patch.touches;decide +kernel) edge053
lemma flow055_056 : Sweep system tests HasRoutes patch055 patch056 :=
  Sweep.join cell055 cell056 (by unfold Patch.touches;decide +kernel) edge055
lemma flow053_056 : Sweep system tests HasRoutes patch053 patch056 :=
  Sweep.join flow053_054 flow055_056 (by unfold Patch.touches;decide +kernel) edge054
lemma flow057_058 : Sweep system tests HasRoutes patch057 patch058 :=
  Sweep.join cell057 cell058 (by unfold Patch.touches;decide +kernel) edge057
lemma flow057_059 : Sweep system tests HasRoutes patch057 patch059 :=
  Sweep.join flow057_058 cell059 (by unfold Patch.touches;decide +kernel) edge058
lemma flow053_059 : Sweep system tests HasRoutes patch053 patch059 :=
  Sweep.join flow053_056 flow057_059 (by unfold Patch.touches;decide +kernel) edge056
lemma flow060_061 : Sweep system tests HasRoutes patch060 patch061 :=
  Sweep.join cell060 cell061 (by unfold Patch.touches;decide +kernel) edge060
lemma flow060_062 : Sweep system tests HasRoutes patch060 patch062 :=
  Sweep.join flow060_061 cell062 (by unfold Patch.touches;decide +kernel) edge061
lemma flow063_064 : Sweep system tests HasRoutes patch063 patch064 :=
  Sweep.join cell063 cell064 (by unfold Patch.touches;decide +kernel) edge063
lemma flow063_065 : Sweep system tests HasRoutes patch063 patch065 :=
  Sweep.join flow063_064 cell065 (by unfold Patch.touches;decide +kernel) edge064
lemma flow060_065 : Sweep system tests HasRoutes patch060 patch065 :=
  Sweep.join flow060_062 flow063_065 (by unfold Patch.touches;decide +kernel) edge062
lemma flow053_065 : Sweep system tests HasRoutes patch053 patch065 :=
  Sweep.join flow053_059 flow060_065 (by unfold Patch.touches;decide +kernel) edge059
lemma flow066_067 : Sweep system tests HasRoutes patch066 patch067 :=
  Sweep.join cell066 cell067 (by unfold Patch.touches;decide +kernel) edge066
lemma flow068_069 : Sweep system tests HasRoutes patch068 patch069 :=
  Sweep.join cell068 cell069 (by unfold Patch.touches;decide +kernel) edge068
lemma flow066_069 : Sweep system tests HasRoutes patch066 patch069 :=
  Sweep.join flow066_067 flow068_069 (by unfold Patch.touches;decide +kernel) edge067
lemma flow070_071 : Sweep system tests HasRoutes patch070 patch071 :=
  Sweep.join cell070 cell071 (by unfold Patch.touches;decide +kernel) edge070
lemma flow070_072 : Sweep system tests HasRoutes patch070 patch072 :=
  Sweep.join flow070_071 cell072 (by unfold Patch.touches;decide +kernel) edge071
lemma flow066_072 : Sweep system tests HasRoutes patch066 patch072 :=
  Sweep.join flow066_069 flow070_072 (by unfold Patch.touches;decide +kernel) edge069
lemma flow073_074 : Sweep system tests HasRoutes patch073 patch074 :=
  Sweep.join cell073 cell074 (by unfold Patch.touches;decide +kernel) edge073
lemma flow073_075 : Sweep system tests HasRoutes patch073 patch075 :=
  Sweep.join flow073_074 cell075 (by unfold Patch.touches;decide +kernel) edge074
lemma flow076_077 : Sweep system tests HasRoutes patch076 patch077 :=
  Sweep.join cell076 cell077 (by unfold Patch.touches;decide +kernel) edge076
lemma flow076_078 : Sweep system tests HasRoutes patch076 patch078 :=
  Sweep.join flow076_077 cell078 (by unfold Patch.touches;decide +kernel) edge077
lemma flow073_078 : Sweep system tests HasRoutes patch073 patch078 :=
  Sweep.join flow073_075 flow076_078 (by unfold Patch.touches;decide +kernel) edge075
lemma flow066_078 : Sweep system tests HasRoutes patch066 patch078 :=
  Sweep.join flow066_072 flow073_078 (by unfold Patch.touches;decide +kernel) edge072
lemma flow053_078 : Sweep system tests HasRoutes patch053 patch078 :=
  Sweep.join flow053_065 flow066_078 (by unfold Patch.touches;decide +kernel) edge065
lemma flow079_080 : Sweep system tests HasRoutes patch079 patch080 :=
  Sweep.join cell079 cell080 (by unfold Patch.touches;decide +kernel) edge079
lemma flow081_082 : Sweep system tests HasRoutes patch081 patch082 :=
  Sweep.join cell081 cell082 (by unfold Patch.touches;decide +kernel) edge081
lemma flow079_082 : Sweep system tests HasRoutes patch079 patch082 :=
  Sweep.join flow079_080 flow081_082 (by unfold Patch.touches;decide +kernel) edge080
lemma flow083_084 : Sweep system tests HasRoutes patch083 patch084 :=
  Sweep.join cell083 cell084 (by unfold Patch.touches;decide +kernel) edge083
lemma flow083_085 : Sweep system tests HasRoutes patch083 patch085 :=
  Sweep.join flow083_084 cell085 (by unfold Patch.touches;decide +kernel) edge084
lemma flow079_085 : Sweep system tests HasRoutes patch079 patch085 :=
  Sweep.join flow079_082 flow083_085 (by unfold Patch.touches;decide +kernel) edge082
lemma flow086_087 : Sweep system tests HasRoutes patch086 patch087 :=
  Sweep.join cell086 cell087 (by unfold Patch.touches;decide +kernel) edge086
lemma flow086_088 : Sweep system tests HasRoutes patch086 patch088 :=
  Sweep.join flow086_087 cell088 (by unfold Patch.touches;decide +kernel) edge087
lemma flow089_090 : Sweep system tests HasRoutes patch089 patch090 :=
  Sweep.join cell089 cell090 (by unfold Patch.touches;decide +kernel) edge089
lemma flow089_091 : Sweep system tests HasRoutes patch089 patch091 :=
  Sweep.join flow089_090 cell091 (by unfold Patch.touches;decide +kernel) edge090
lemma flow086_091 : Sweep system tests HasRoutes patch086 patch091 :=
  Sweep.join flow086_088 flow089_091 (by unfold Patch.touches;decide +kernel) edge088
lemma flow079_091 : Sweep system tests HasRoutes patch079 patch091 :=
  Sweep.join flow079_085 flow086_091 (by unfold Patch.touches;decide +kernel) edge085
lemma flow092_093 : Sweep system tests HasRoutes patch092 patch093 :=
  Sweep.join cell092 cell093 (by unfold Patch.touches;decide +kernel) edge092
lemma flow094_095 : Sweep system tests HasRoutes patch094 patch095 :=
  Sweep.join cell094 cell095 (by unfold Patch.touches;decide +kernel) edge094
lemma flow092_095 : Sweep system tests HasRoutes patch092 patch095 :=
  Sweep.join flow092_093 flow094_095 (by unfold Patch.touches;decide +kernel) edge093
lemma flow096_097 : Sweep system tests HasRoutes patch096 patch097 :=
  Sweep.join cell096 cell097 (by unfold Patch.touches;decide +kernel) edge096
lemma flow096_098 : Sweep system tests HasRoutes patch096 patch098 :=
  Sweep.join flow096_097 cell098 (by unfold Patch.touches;decide +kernel) edge097
lemma flow092_098 : Sweep system tests HasRoutes patch092 patch098 :=
  Sweep.join flow092_095 flow096_098 (by unfold Patch.touches;decide +kernel) edge095
lemma flow099_100 : Sweep system tests HasRoutes patch099 patch100 :=
  Sweep.join cell099 cell100 (by unfold Patch.touches;decide +kernel) edge099
lemma flow099_101 : Sweep system tests HasRoutes patch099 patch101 :=
  Sweep.join flow099_100 cell101 (by unfold Patch.touches;decide +kernel) edge100
lemma flow102_103 : Sweep system tests HasRoutes patch102 patch103 :=
  Sweep.join cell102 cell103 (by unfold Patch.touches;decide +kernel) edge102
lemma flow102_104 : Sweep system tests HasRoutes patch102 patch104 :=
  Sweep.join flow102_103 cell104 (by unfold Patch.touches;decide +kernel) edge103
lemma flow099_104 : Sweep system tests HasRoutes patch099 patch104 :=
  Sweep.join flow099_101 flow102_104 (by unfold Patch.touches;decide +kernel) edge101
lemma flow092_104 : Sweep system tests HasRoutes patch092 patch104 :=
  Sweep.join flow092_098 flow099_104 (by unfold Patch.touches;decide +kernel) edge098
lemma flow079_104 : Sweep system tests HasRoutes patch079 patch104 :=
  Sweep.join flow079_091 flow092_104 (by unfold Patch.touches;decide +kernel) edge091
lemma flow053_104 : Sweep system tests HasRoutes patch053 patch104 :=
  Sweep.join flow053_078 flow079_104 (by unfold Patch.touches;decide +kernel) edge078
lemma flow000_104 : Sweep system tests HasRoutes patch000 patch104 :=
  Sweep.join flow000_052 flow053_104 (by unfold Patch.touches;decide +kernel) edge052
theorem routes {s : ℝ} (hs : s∈Set.Icc (1816/16384:ℝ) (3696/16384)) : HasRoutes s (path s) := by
  rw [← first,← last] at hs
  exact flow000_104.transfer part000_104 hs
end PL01.Family.TwoQuery.Slate.Gamma

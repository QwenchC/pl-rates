import Papers.HazelSweep
import Papers.CedarAPath
import Papers.HazelA000
import Papers.HazelA001
import Papers.HazelA002
import Papers.HazelA003
import Papers.HazelA004
import Papers.HazelA005
import Papers.HazelA006
import Papers.HazelA007
import Papers.HazelA008
import Papers.HazelA009
import Papers.HazelA010
import Papers.HazelA011
import Papers.HazelA012
import Papers.HazelA013
import Papers.HazelA014
import Papers.HazelA015
import Papers.HazelA016
import Papers.HazelA017
import Papers.HazelA018
import Papers.HazelA019
import Papers.HazelA020
import Papers.HazelA021
import Papers.HazelA022
import Papers.HazelA023
import Papers.HazelA024
import Papers.HazelA025
import Papers.HazelA026
import Papers.HazelA027
import Papers.HazelA028
import Papers.HazelA029
import Papers.HazelA030
import Papers.HazelA031
import Papers.HazelA032
import Papers.HazelA033
import Papers.HazelA034
import Papers.HazelA035
import Papers.HazelA036
import Papers.HazelA037
import Papers.HazelA038
import Papers.HazelA039
import Papers.HazelA040
import Papers.HazelA041
import Papers.HazelA042
import Papers.HazelA043
import Papers.HazelA044
import Papers.HazelA045
import Papers.HazelA046
import Papers.HazelA047
import Papers.HazelA048
import Papers.HazelA049
import Papers.HazelA050
import Papers.HazelA051
import Papers.HazelA052
import Papers.HazelA053
import Papers.HazelA054
import Papers.HazelA055
import Papers.HazelA056
import Papers.HazelA057
import Papers.HazelA058
import Papers.HazelA059
import Papers.HazelA060
import Papers.HazelA061
import Papers.HazelA062
import Papers.HazelA063
import Papers.HazelA064
import Papers.HazelA065
import Papers.HazelA066
import Papers.HazelA067
import Papers.HazelA068
import Papers.HazelA069
import Papers.HazelA070
import Papers.HazelA071
import Papers.HazelA072
import Papers.HazelA073
import Papers.HazelA074
import Papers.HazelA075
import Papers.HazelA076
import Papers.HazelA077
import Papers.HazelA078
import Papers.HazelA079
import Papers.HazelA080
import Papers.HazelA081
import Papers.HazelA082
import Papers.HazelA083
import Papers.HazelA084
import Papers.HazelA085
import Papers.HazelA086
import Papers.HazelA087
import Papers.HazelA088
import Papers.HazelA089
import Papers.HazelA090
import Papers.HazelA091
import Papers.HazelA092
import Papers.HazelA093
import Papers.HazelA094
import Papers.HazelA095
import Papers.HazelA096
import Papers.HazelA097
import Papers.HazelA098
import Papers.HazelA099
import Papers.HazelA100
import Papers.HazelA101
import Papers.HazelA102
import Papers.HazelA103
import Papers.HazelA104
import Papers.HazelA105
import Papers.HazelA106
import Papers.HazelA107
import Papers.HazelA108
import Papers.HazelA109
import Papers.HazelA110
import Papers.HazelA111
import Papers.HazelA112
import Papers.HazelA113
import Papers.HazelA114
import Papers.HazelA115
import Papers.HazelA116
import Papers.HazelA117
import Papers.HazelA118
import Papers.HazelA119
import Papers.HazelA120
import Papers.HazelA121
import Papers.HazelA122
import Papers.HazelA123
import Papers.HazelA124
import Papers.HazelA125
import Papers.HazelA126
import Papers.HazelA127
import Papers.HazelA128
import Papers.HazelA129
import Papers.HazelA130
import Papers.HazelA131
import Papers.HazelA132
import Papers.HazelA133
import Papers.HazelA134
import Papers.HazelA135
import Papers.HazelA136
import Papers.HazelA137
import Papers.HazelA138
import Papers.HazelA139
import Papers.HazelA140
import Papers.HazelA141
import Papers.HazelA142
import Papers.HazelA143
import Papers.HazelA144
import Papers.HazelA145
import Papers.HazelA146
import Papers.HazelA147
import Papers.HazelA148
import Papers.HazelA149
import Papers.HazelA150
import Papers.HazelA151
import Papers.HazelA152
import Papers.HazelA153
import Papers.HazelA154
import Papers.HazelA155
import Papers.HazelA156
import Papers.HazelA157
import Papers.HazelA158
namespace PL01.Family.TwoQuery.Slate.Alpha
open Plane
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
def HasRoutes (e : ℝ) (v : Point cfg) :=
  (lawA6R.okay (args e v) ∧ lawA6S.okay (args e v) ∧ lawA6L.okay (args e v)) ∨
  (lawA7R.okay (args e v) ∧ lawA7S.okay (args e v) ∧ lawA7L.okay (args e v))
lemma cell000 : Sweep system tests HasRoutes patch000 patch000 := by
  apply Sweep.cell checked000
  intro s hs
  exact Or.inl (⟨resolve checked000 verifiedA6R_A000 s hs,
    resolve checked000 verifiedA6S_A000 s hs,
    resolve checked000 verifiedA6L_A000 s hs⟩)
lemma cell001 : Sweep system tests HasRoutes patch001 patch001 := by
  apply Sweep.cell checked001
  intro s hs
  exact Or.inl (⟨resolve checked001 verifiedA6R_A001 s hs,
    resolve checked001 verifiedA6S_A001 s hs,
    resolve checked001 verifiedA6L_A001 s hs⟩)
lemma cell002 : Sweep system tests HasRoutes patch002 patch002 := by
  apply Sweep.cell checked002
  intro s hs
  exact Or.inl (⟨resolve checked002 verifiedA6R_A002 s hs,
    resolve checked002 verifiedA6S_A002 s hs,
    resolve checked002 verifiedA6L_A002 s hs⟩)
lemma cell003 : Sweep system tests HasRoutes patch003 patch003 := by
  apply Sweep.cell checked003
  intro s hs
  exact Or.inl (⟨resolve checked003 verifiedA6R_A003 s hs,
    resolve checked003 verifiedA6S_A003 s hs,
    resolve checked003 verifiedA6L_A003 s hs⟩)
lemma cell004 : Sweep system tests HasRoutes patch004 patch004 := by
  apply Sweep.cell checked004
  intro s hs
  exact Or.inl (⟨resolve checked004 verifiedA6R_A004 s hs,
    resolve checked004 verifiedA6S_A004 s hs,
    resolve checked004 verifiedA6L_A004 s hs⟩)
lemma cell005 : Sweep system tests HasRoutes patch005 patch005 := by
  apply Sweep.cell checked005
  intro s hs
  exact Or.inl (⟨resolve checked005 verifiedA6R_A005 s hs,
    resolve checked005 verifiedA6S_A005 s hs,
    resolve checked005 verifiedA6L_A005 s hs⟩)
lemma cell006 : Sweep system tests HasRoutes patch006 patch006 := by
  apply Sweep.cell checked006
  intro s hs
  exact Or.inl (⟨resolve checked006 verifiedA6R_A006 s hs,
    resolve checked006 verifiedA6S_A006 s hs,
    resolve checked006 verifiedA6L_A006 s hs⟩)
lemma cell007 : Sweep system tests HasRoutes patch007 patch007 := by
  apply Sweep.cell checked007
  intro s hs
  exact Or.inl (⟨resolve checked007 verifiedA6R_A007 s hs,
    resolve checked007 verifiedA6S_A007 s hs,
    resolve checked007 verifiedA6L_A007 s hs⟩)
lemma cell008 : Sweep system tests HasRoutes patch008 patch008 := by
  apply Sweep.cell checked008
  intro s hs
  exact Or.inl (⟨resolve checked008 verifiedA6R_A008 s hs,
    resolve checked008 verifiedA6S_A008 s hs,
    resolve checked008 verifiedA6L_A008 s hs⟩)
lemma cell009 : Sweep system tests HasRoutes patch009 patch009 := by
  apply Sweep.cell checked009
  intro s hs
  exact Or.inl (⟨resolve checked009 verifiedA6R_A009 s hs,
    resolve checked009 verifiedA6S_A009 s hs,
    resolve checked009 verifiedA6L_A009 s hs⟩)
lemma cell010 : Sweep system tests HasRoutes patch010 patch010 := by
  apply Sweep.cell checked010
  intro s hs
  exact Or.inl (⟨resolve checked010 verifiedA6R_A010 s hs,
    resolve checked010 verifiedA6S_A010 s hs,
    resolve checked010 verifiedA6L_A010 s hs⟩)
lemma cell011 : Sweep system tests HasRoutes patch011 patch011 := by
  apply Sweep.cell checked011
  intro s hs
  exact Or.inl (⟨resolve checked011 verifiedA6R_A011 s hs,
    resolve checked011 verifiedA6S_A011 s hs,
    resolve checked011 verifiedA6L_A011 s hs⟩)
lemma cell012 : Sweep system tests HasRoutes patch012 patch012 := by
  apply Sweep.cell checked012
  intro s hs
  exact Or.inl (⟨resolve checked012 verifiedA6R_A012 s hs,
    resolve checked012 verifiedA6S_A012 s hs,
    resolve checked012 verifiedA6L_A012 s hs⟩)
lemma cell013 : Sweep system tests HasRoutes patch013 patch013 := by
  apply Sweep.cell checked013
  intro s hs
  exact Or.inl (⟨resolve checked013 verifiedA6R_A013 s hs,
    resolve checked013 verifiedA6S_A013 s hs,
    resolve checked013 verifiedA6L_A013 s hs⟩)
lemma cell014 : Sweep system tests HasRoutes patch014 patch014 := by
  apply Sweep.cell checked014
  intro s hs
  exact Or.inl (⟨resolve checked014 verifiedA6R_A014 s hs,
    resolve checked014 verifiedA6S_A014 s hs,
    resolve checked014 verifiedA6L_A014 s hs⟩)
lemma cell015 : Sweep system tests HasRoutes patch015 patch015 := by
  apply Sweep.cell checked015
  intro s hs
  exact Or.inl (⟨resolve checked015 verifiedA6R_A015 s hs,
    resolve checked015 verifiedA6S_A015 s hs,
    resolve checked015 verifiedA6L_A015 s hs⟩)
lemma cell016 : Sweep system tests HasRoutes patch016 patch016 := by
  apply Sweep.cell checked016
  intro s hs
  exact Or.inl (⟨resolve checked016 verifiedA6R_A016 s hs,
    resolve checked016 verifiedA6S_A016 s hs,
    resolve checked016 verifiedA6L_A016 s hs⟩)
lemma cell017 : Sweep system tests HasRoutes patch017 patch017 := by
  apply Sweep.cell checked017
  intro s hs
  exact Or.inl (⟨resolve checked017 verifiedA6R_A017 s hs,
    resolve checked017 verifiedA6S_A017 s hs,
    resolve checked017 verifiedA6L_A017 s hs⟩)
lemma cell018 : Sweep system tests HasRoutes patch018 patch018 := by
  apply Sweep.cell checked018
  intro s hs
  exact Or.inl (⟨resolve checked018 verifiedA6R_A018 s hs,
    resolve checked018 verifiedA6S_A018 s hs,
    resolve checked018 verifiedA6L_A018 s hs⟩)
lemma cell019 : Sweep system tests HasRoutes patch019 patch019 := by
  apply Sweep.cell checked019
  intro s hs
  exact Or.inl (⟨resolve checked019 verifiedA6R_A019 s hs,
    resolve checked019 verifiedA6S_A019 s hs,
    resolve checked019 verifiedA6L_A019 s hs⟩)
lemma cell020 : Sweep system tests HasRoutes patch020 patch020 := by
  apply Sweep.cell checked020
  intro s hs
  exact Or.inl (⟨resolve checked020 verifiedA6R_A020 s hs,
    resolve checked020 verifiedA6S_A020 s hs,
    resolve checked020 verifiedA6L_A020 s hs⟩)
lemma cell021 : Sweep system tests HasRoutes patch021 patch021 := by
  apply Sweep.cell checked021
  intro s hs
  exact Or.inl (⟨resolve checked021 verifiedA6R_A021 s hs,
    resolve checked021 verifiedA6S_A021 s hs,
    resolve checked021 verifiedA6L_A021 s hs⟩)
lemma cell022 : Sweep system tests HasRoutes patch022 patch022 := by
  apply Sweep.cell checked022
  intro s hs
  exact Or.inl (⟨resolve checked022 verifiedA6R_A022 s hs,
    resolve checked022 verifiedA6S_A022 s hs,
    resolve checked022 verifiedA6L_A022 s hs⟩)
lemma cell023 : Sweep system tests HasRoutes patch023 patch023 := by
  apply Sweep.cell checked023
  intro s hs
  exact Or.inl (⟨resolve checked023 verifiedA6R_A023 s hs,
    resolve checked023 verifiedA6S_A023 s hs,
    resolve checked023 verifiedA6L_A023 s hs⟩)
lemma cell024 : Sweep system tests HasRoutes patch024 patch024 := by
  apply Sweep.cell checked024
  intro s hs
  exact Or.inl (⟨resolve checked024 verifiedA6R_A024 s hs,
    resolve checked024 verifiedA6S_A024 s hs,
    resolve checked024 verifiedA6L_A024 s hs⟩)
lemma cell025 : Sweep system tests HasRoutes patch025 patch025 := by
  apply Sweep.cell checked025
  intro s hs
  exact Or.inl (⟨resolve checked025 verifiedA6R_A025 s hs,
    resolve checked025 verifiedA6S_A025 s hs,
    resolve checked025 verifiedA6L_A025 s hs⟩)
lemma cell026 : Sweep system tests HasRoutes patch026 patch026 := by
  apply Sweep.cell checked026
  intro s hs
  exact Or.inl (⟨resolve checked026 verifiedA6R_A026 s hs,
    resolve checked026 verifiedA6S_A026 s hs,
    resolve checked026 verifiedA6L_A026 s hs⟩)
lemma cell027 : Sweep system tests HasRoutes patch027 patch027 := by
  apply Sweep.cell checked027
  intro s hs
  exact Or.inl (⟨resolve checked027 verifiedA6R_A027 s hs,
    resolve checked027 verifiedA6S_A027 s hs,
    resolve checked027 verifiedA6L_A027 s hs⟩)
lemma cell028 : Sweep system tests HasRoutes patch028 patch028 := by
  apply Sweep.cell checked028
  intro s hs
  exact Or.inl (⟨resolve checked028 verifiedA6R_A028 s hs,
    resolve checked028 verifiedA6S_A028 s hs,
    resolve checked028 verifiedA6L_A028 s hs⟩)
lemma cell029 : Sweep system tests HasRoutes patch029 patch029 := by
  apply Sweep.cell checked029
  intro s hs
  exact Or.inl (⟨resolve checked029 verifiedA6R_A029 s hs,
    resolve checked029 verifiedA6S_A029 s hs,
    resolve checked029 verifiedA6L_A029 s hs⟩)
lemma cell030 : Sweep system tests HasRoutes patch030 patch030 := by
  apply Sweep.cell checked030
  intro s hs
  exact Or.inl (⟨resolve checked030 verifiedA6R_A030 s hs,
    resolve checked030 verifiedA6S_A030 s hs,
    resolve checked030 verifiedA6L_A030 s hs⟩)
lemma cell031 : Sweep system tests HasRoutes patch031 patch031 := by
  apply Sweep.cell checked031
  intro s hs
  exact Or.inl (⟨resolve checked031 verifiedA6R_A031 s hs,
    resolve checked031 verifiedA6S_A031 s hs,
    resolve checked031 verifiedA6L_A031 s hs⟩)
lemma cell032 : Sweep system tests HasRoutes patch032 patch032 := by
  apply Sweep.cell checked032
  intro s hs
  exact Or.inl (⟨resolve checked032 verifiedA6R_A032 s hs,
    resolve checked032 verifiedA6S_A032 s hs,
    resolve checked032 verifiedA6L_A032 s hs⟩)
lemma cell033 : Sweep system tests HasRoutes patch033 patch033 := by
  apply Sweep.cell checked033
  intro s hs
  exact Or.inl (⟨resolve checked033 verifiedA6R_A033 s hs,
    resolve checked033 verifiedA6S_A033 s hs,
    resolve checked033 verifiedA6L_A033 s hs⟩)
lemma cell034 : Sweep system tests HasRoutes patch034 patch034 := by
  apply Sweep.cell checked034
  intro s hs
  exact Or.inl (⟨resolve checked034 verifiedA6R_A034 s hs,
    resolve checked034 verifiedA6S_A034 s hs,
    resolve checked034 verifiedA6L_A034 s hs⟩)
lemma cell035 : Sweep system tests HasRoutes patch035 patch035 := by
  apply Sweep.cell checked035
  intro s hs
  exact Or.inl (⟨resolve checked035 verifiedA6R_A035 s hs,
    resolve checked035 verifiedA6S_A035 s hs,
    resolve checked035 verifiedA6L_A035 s hs⟩)
lemma cell036 : Sweep system tests HasRoutes patch036 patch036 := by
  apply Sweep.cell checked036
  intro s hs
  exact Or.inl (⟨resolve checked036 verifiedA6R_A036 s hs,
    resolve checked036 verifiedA6S_A036 s hs,
    resolve checked036 verifiedA6L_A036 s hs⟩)
lemma cell037 : Sweep system tests HasRoutes patch037 patch037 := by
  apply Sweep.cell checked037
  intro s hs
  exact Or.inl (⟨resolve checked037 verifiedA6R_A037 s hs,
    resolve checked037 verifiedA6S_A037 s hs,
    resolve checked037 verifiedA6L_A037 s hs⟩)
lemma cell038 : Sweep system tests HasRoutes patch038 patch038 := by
  apply Sweep.cell checked038
  intro s hs
  exact Or.inl (⟨resolve checked038 verifiedA6R_A038 s hs,
    resolve checked038 verifiedA6S_A038 s hs,
    resolve checked038 verifiedA6L_A038 s hs⟩)
lemma cell039 : Sweep system tests HasRoutes patch039 patch039 := by
  apply Sweep.cell checked039
  intro s hs
  exact Or.inl (⟨resolve checked039 verifiedA6R_A039 s hs,
    resolve checked039 verifiedA6S_A039 s hs,
    resolve checked039 verifiedA6L_A039 s hs⟩)
lemma cell040 : Sweep system tests HasRoutes patch040 patch040 := by
  apply Sweep.cell checked040
  intro s hs
  exact Or.inl (⟨resolve checked040 verifiedA6R_A040 s hs,
    resolve checked040 verifiedA6S_A040 s hs,
    resolve checked040 verifiedA6L_A040 s hs⟩)
lemma cell041 : Sweep system tests HasRoutes patch041 patch041 := by
  apply Sweep.cell checked041
  intro s hs
  exact Or.inl (⟨resolve checked041 verifiedA6R_A041 s hs,
    resolve checked041 verifiedA6S_A041 s hs,
    resolve checked041 verifiedA6L_A041 s hs⟩)
lemma cell042 : Sweep system tests HasRoutes patch042 patch042 := by
  apply Sweep.cell checked042
  intro s hs
  exact Or.inl (⟨resolve checked042 verifiedA6R_A042 s hs,
    resolve checked042 verifiedA6S_A042 s hs,
    resolve checked042 verifiedA6L_A042 s hs⟩)
lemma cell043 : Sweep system tests HasRoutes patch043 patch043 := by
  apply Sweep.cell checked043
  intro s hs
  exact Or.inl (⟨resolve checked043 verifiedA6R_A043 s hs,
    resolve checked043 verifiedA6S_A043 s hs,
    resolve checked043 verifiedA6L_A043 s hs⟩)
lemma cell044 : Sweep system tests HasRoutes patch044 patch044 := by
  apply Sweep.cell checked044
  intro s hs
  exact Or.inl (⟨resolve checked044 verifiedA6R_A044 s hs,
    resolve checked044 verifiedA6S_A044 s hs,
    resolve checked044 verifiedA6L_A044 s hs⟩)
lemma cell045 : Sweep system tests HasRoutes patch045 patch045 := by
  apply Sweep.cell checked045
  intro s hs
  exact Or.inl (⟨resolve checked045 verifiedA6R_A045 s hs,
    resolve checked045 verifiedA6S_A045 s hs,
    resolve checked045 verifiedA6L_A045 s hs⟩)
lemma cell046 : Sweep system tests HasRoutes patch046 patch046 := by
  apply Sweep.cell checked046
  intro s hs
  exact Or.inl (⟨resolve checked046 verifiedA6R_A046 s hs,
    resolve checked046 verifiedA6S_A046 s hs,
    resolve checked046 verifiedA6L_A046 s hs⟩)
lemma cell047 : Sweep system tests HasRoutes patch047 patch047 := by
  apply Sweep.cell checked047
  intro s hs
  exact Or.inl (⟨resolve checked047 verifiedA6R_A047 s hs,
    resolve checked047 verifiedA6S_A047 s hs,
    resolve checked047 verifiedA6L_A047 s hs⟩)
lemma cell048 : Sweep system tests HasRoutes patch048 patch048 := by
  apply Sweep.cell checked048
  intro s hs
  exact Or.inl (⟨resolve checked048 verifiedA6R_A048 s hs,
    resolve checked048 verifiedA6S_A048 s hs,
    resolve checked048 verifiedA6L_A048 s hs⟩)
lemma cell049 : Sweep system tests HasRoutes patch049 patch049 := by
  apply Sweep.cell checked049
  intro s hs
  exact Or.inl (⟨resolve checked049 verifiedA6R_A049 s hs,
    resolve checked049 verifiedA6S_A049 s hs,
    resolve checked049 verifiedA6L_A049 s hs⟩)
lemma cell050 : Sweep system tests HasRoutes patch050 patch050 := by
  apply Sweep.cell checked050
  intro s hs
  exact Or.inl (⟨resolve checked050 verifiedA6R_A050 s hs,
    resolve checked050 verifiedA6S_A050 s hs,
    resolve checked050 verifiedA6L_A050 s hs⟩)
lemma cell051 : Sweep system tests HasRoutes patch051 patch051 := by
  apply Sweep.cell checked051
  intro s hs
  exact Or.inl (⟨resolve checked051 verifiedA6R_A051 s hs,
    resolve checked051 verifiedA6S_A051 s hs,
    resolve checked051 verifiedA6L_A051 s hs⟩)
lemma cell052 : Sweep system tests HasRoutes patch052 patch052 := by
  apply Sweep.cell checked052
  intro s hs
  exact Or.inl (⟨resolve checked052 verifiedA6R_A052 s hs,
    resolve checked052 verifiedA6S_A052 s hs,
    resolve checked052 verifiedA6L_A052 s hs⟩)
lemma cell053 : Sweep system tests HasRoutes patch053 patch053 := by
  apply Sweep.cell checked053
  intro s hs
  exact Or.inl (⟨resolve checked053 verifiedA6R_A053 s hs,
    resolve checked053 verifiedA6S_A053 s hs,
    resolve checked053 verifiedA6L_A053 s hs⟩)
lemma cell054 : Sweep system tests HasRoutes patch054 patch054 := by
  apply Sweep.cell checked054
  intro s hs
  exact Or.inl (⟨resolve checked054 verifiedA6R_A054 s hs,
    resolve checked054 verifiedA6S_A054 s hs,
    resolve checked054 verifiedA6L_A054 s hs⟩)
lemma cell055 : Sweep system tests HasRoutes patch055 patch055 := by
  apply Sweep.cell checked055
  intro s hs
  exact Or.inl (⟨resolve checked055 verifiedA6R_A055 s hs,
    resolve checked055 verifiedA6S_A055 s hs,
    resolve checked055 verifiedA6L_A055 s hs⟩)
lemma cell056 : Sweep system tests HasRoutes patch056 patch056 := by
  apply Sweep.cell checked056
  intro s hs
  exact Or.inl (⟨resolve checked056 verifiedA6R_A056 s hs,
    resolve checked056 verifiedA6S_A056 s hs,
    resolve checked056 verifiedA6L_A056 s hs⟩)
lemma cell057 : Sweep system tests HasRoutes patch057 patch057 := by
  apply Sweep.cell checked057
  intro s hs
  exact Or.inl (⟨resolve checked057 verifiedA6R_A057 s hs,
    resolve checked057 verifiedA6S_A057 s hs,
    resolve checked057 verifiedA6L_A057 s hs⟩)
lemma cell058 : Sweep system tests HasRoutes patch058 patch058 := by
  apply Sweep.cell checked058
  intro s hs
  exact Or.inl (⟨resolve checked058 verifiedA6R_A058 s hs,
    resolve checked058 verifiedA6S_A058 s hs,
    resolve checked058 verifiedA6L_A058 s hs⟩)
lemma cell059 : Sweep system tests HasRoutes patch059 patch059 := by
  apply Sweep.cell checked059
  intro s hs
  exact Or.inl (⟨resolve checked059 verifiedA6R_A059 s hs,
    resolve checked059 verifiedA6S_A059 s hs,
    resolve checked059 verifiedA6L_A059 s hs⟩)
lemma cell060 : Sweep system tests HasRoutes patch060 patch060 := by
  apply Sweep.cell checked060
  intro s hs
  exact Or.inl (⟨resolve checked060 verifiedA6R_A060 s hs,
    resolve checked060 verifiedA6S_A060 s hs,
    resolve checked060 verifiedA6L_A060 s hs⟩)
lemma cell061 : Sweep system tests HasRoutes patch061 patch061 := by
  apply Sweep.cell checked061
  intro s hs
  exact Or.inl (⟨resolve checked061 verifiedA6R_A061 s hs,
    resolve checked061 verifiedA6S_A061 s hs,
    resolve checked061 verifiedA6L_A061 s hs⟩)
lemma cell062 : Sweep system tests HasRoutes patch062 patch062 := by
  apply Sweep.cell checked062
  intro s hs
  exact Or.inl (⟨resolve checked062 verifiedA6R_A062 s hs,
    resolve checked062 verifiedA6S_A062 s hs,
    resolve checked062 verifiedA6L_A062 s hs⟩)
lemma cell063 : Sweep system tests HasRoutes patch063 patch063 := by
  apply Sweep.cell checked063
  intro s hs
  exact Or.inl (⟨resolve checked063 verifiedA6R_A063 s hs,
    resolve checked063 verifiedA6S_A063 s hs,
    resolve checked063 verifiedA6L_A063 s hs⟩)
lemma cell064 : Sweep system tests HasRoutes patch064 patch064 := by
  apply Sweep.cell checked064
  intro s hs
  exact Or.inl (⟨resolve checked064 verifiedA6R_A064 s hs,
    resolve checked064 verifiedA6S_A064 s hs,
    resolve checked064 verifiedA6L_A064 s hs⟩)
lemma cell065 : Sweep system tests HasRoutes patch065 patch065 := by
  apply Sweep.cell checked065
  intro s hs
  exact Or.inr (⟨resolve checked065 verifiedA7R_A065 s hs,
    resolve checked065 verifiedA7S_A065 s hs,
    resolve checked065 verifiedA7L_A065 s hs⟩)
lemma cell066 : Sweep system tests HasRoutes patch066 patch066 := by
  apply Sweep.cell checked066
  intro s hs
  exact Or.inr (⟨resolve checked066 verifiedA7R_A066 s hs,
    resolve checked066 verifiedA7S_A066 s hs,
    resolve checked066 verifiedA7L_A066 s hs⟩)
lemma cell067 : Sweep system tests HasRoutes patch067 patch067 := by
  apply Sweep.cell checked067
  intro s hs
  exact Or.inr (⟨resolve checked067 verifiedA7R_A067 s hs,
    resolve checked067 verifiedA7S_A067 s hs,
    resolve checked067 verifiedA7L_A067 s hs⟩)
lemma cell068 : Sweep system tests HasRoutes patch068 patch068 := by
  apply Sweep.cell checked068
  intro s hs
  exact Or.inr (⟨resolve checked068 verifiedA7R_A068 s hs,
    resolve checked068 verifiedA7S_A068 s hs,
    resolve checked068 verifiedA7L_A068 s hs⟩)
lemma cell069 : Sweep system tests HasRoutes patch069 patch069 := by
  apply Sweep.cell checked069
  intro s hs
  exact Or.inr (⟨resolve checked069 verifiedA7R_A069 s hs,
    resolve checked069 verifiedA7S_A069 s hs,
    resolve checked069 verifiedA7L_A069 s hs⟩)
lemma cell070 : Sweep system tests HasRoutes patch070 patch070 := by
  apply Sweep.cell checked070
  intro s hs
  exact Or.inr (⟨resolve checked070 verifiedA7R_A070 s hs,
    resolve checked070 verifiedA7S_A070 s hs,
    resolve checked070 verifiedA7L_A070 s hs⟩)
lemma cell071 : Sweep system tests HasRoutes patch071 patch071 := by
  apply Sweep.cell checked071
  intro s hs
  exact Or.inr (⟨resolve checked071 verifiedA7R_A071 s hs,
    resolve checked071 verifiedA7S_A071 s hs,
    resolve checked071 verifiedA7L_A071 s hs⟩)
lemma cell072 : Sweep system tests HasRoutes patch072 patch072 := by
  apply Sweep.cell checked072
  intro s hs
  exact Or.inr (⟨resolve checked072 verifiedA7R_A072 s hs,
    resolve checked072 verifiedA7S_A072 s hs,
    resolve checked072 verifiedA7L_A072 s hs⟩)
lemma cell073 : Sweep system tests HasRoutes patch073 patch073 := by
  apply Sweep.cell checked073
  intro s hs
  exact Or.inr (⟨resolve checked073 verifiedA7R_A073 s hs,
    resolve checked073 verifiedA7S_A073 s hs,
    resolve checked073 verifiedA7L_A073 s hs⟩)
lemma cell074 : Sweep system tests HasRoutes patch074 patch074 := by
  apply Sweep.cell checked074
  intro s hs
  exact Or.inr (⟨resolve checked074 verifiedA7R_A074 s hs,
    resolve checked074 verifiedA7S_A074 s hs,
    resolve checked074 verifiedA7L_A074 s hs⟩)
lemma cell075 : Sweep system tests HasRoutes patch075 patch075 := by
  apply Sweep.cell checked075
  intro s hs
  exact Or.inr (⟨resolve checked075 verifiedA7R_A075 s hs,
    resolve checked075 verifiedA7S_A075 s hs,
    resolve checked075 verifiedA7L_A075 s hs⟩)
lemma cell076 : Sweep system tests HasRoutes patch076 patch076 := by
  apply Sweep.cell checked076
  intro s hs
  exact Or.inr (⟨resolve checked076 verifiedA7R_A076 s hs,
    resolve checked076 verifiedA7S_A076 s hs,
    resolve checked076 verifiedA7L_A076 s hs⟩)
lemma cell077 : Sweep system tests HasRoutes patch077 patch077 := by
  apply Sweep.cell checked077
  intro s hs
  exact Or.inr (⟨resolve checked077 verifiedA7R_A077 s hs,
    resolve checked077 verifiedA7S_A077 s hs,
    resolve checked077 verifiedA7L_A077 s hs⟩)
lemma cell078 : Sweep system tests HasRoutes patch078 patch078 := by
  apply Sweep.cell checked078
  intro s hs
  exact Or.inr (⟨resolve checked078 verifiedA7R_A078 s hs,
    resolve checked078 verifiedA7S_A078 s hs,
    resolve checked078 verifiedA7L_A078 s hs⟩)
lemma cell079 : Sweep system tests HasRoutes patch079 patch079 := by
  apply Sweep.cell checked079
  intro s hs
  exact Or.inr (⟨resolve checked079 verifiedA7R_A079 s hs,
    resolve checked079 verifiedA7S_A079 s hs,
    resolve checked079 verifiedA7L_A079 s hs⟩)
lemma cell080 : Sweep system tests HasRoutes patch080 patch080 := by
  apply Sweep.cell checked080
  intro s hs
  exact Or.inr (⟨resolve checked080 verifiedA7R_A080 s hs,
    resolve checked080 verifiedA7S_A080 s hs,
    resolve checked080 verifiedA7L_A080 s hs⟩)
lemma cell081 : Sweep system tests HasRoutes patch081 patch081 := by
  apply Sweep.cell checked081
  intro s hs
  exact Or.inr (⟨resolve checked081 verifiedA7R_A081 s hs,
    resolve checked081 verifiedA7S_A081 s hs,
    resolve checked081 verifiedA7L_A081 s hs⟩)
lemma cell082 : Sweep system tests HasRoutes patch082 patch082 := by
  apply Sweep.cell checked082
  intro s hs
  exact Or.inr (⟨resolve checked082 verifiedA7R_A082 s hs,
    resolve checked082 verifiedA7S_A082 s hs,
    resolve checked082 verifiedA7L_A082 s hs⟩)
lemma cell083 : Sweep system tests HasRoutes patch083 patch083 := by
  apply Sweep.cell checked083
  intro s hs
  exact Or.inr (⟨resolve checked083 verifiedA7R_A083 s hs,
    resolve checked083 verifiedA7S_A083 s hs,
    resolve checked083 verifiedA7L_A083 s hs⟩)
lemma cell084 : Sweep system tests HasRoutes patch084 patch084 := by
  apply Sweep.cell checked084
  intro s hs
  exact Or.inr (⟨resolve checked084 verifiedA7R_A084 s hs,
    resolve checked084 verifiedA7S_A084 s hs,
    resolve checked084 verifiedA7L_A084 s hs⟩)
lemma cell085 : Sweep system tests HasRoutes patch085 patch085 := by
  apply Sweep.cell checked085
  intro s hs
  exact Or.inr (⟨resolve checked085 verifiedA7R_A085 s hs,
    resolve checked085 verifiedA7S_A085 s hs,
    resolve checked085 verifiedA7L_A085 s hs⟩)
lemma cell086 : Sweep system tests HasRoutes patch086 patch086 := by
  apply Sweep.cell checked086
  intro s hs
  exact Or.inr (⟨resolve checked086 verifiedA7R_A086 s hs,
    resolve checked086 verifiedA7S_A086 s hs,
    resolve checked086 verifiedA7L_A086 s hs⟩)
lemma cell087 : Sweep system tests HasRoutes patch087 patch087 := by
  apply Sweep.cell checked087
  intro s hs
  exact Or.inr (⟨resolve checked087 verifiedA7R_A087 s hs,
    resolve checked087 verifiedA7S_A087 s hs,
    resolve checked087 verifiedA7L_A087 s hs⟩)
lemma cell088 : Sweep system tests HasRoutes patch088 patch088 := by
  apply Sweep.cell checked088
  intro s hs
  exact Or.inr (⟨resolve checked088 verifiedA7R_A088 s hs,
    resolve checked088 verifiedA7S_A088 s hs,
    resolve checked088 verifiedA7L_A088 s hs⟩)
lemma cell089 : Sweep system tests HasRoutes patch089 patch089 := by
  apply Sweep.cell checked089
  intro s hs
  exact Or.inr (⟨resolve checked089 verifiedA7R_A089 s hs,
    resolve checked089 verifiedA7S_A089 s hs,
    resolve checked089 verifiedA7L_A089 s hs⟩)
lemma cell090 : Sweep system tests HasRoutes patch090 patch090 := by
  apply Sweep.cell checked090
  intro s hs
  exact Or.inr (⟨resolve checked090 verifiedA7R_A090 s hs,
    resolve checked090 verifiedA7S_A090 s hs,
    resolve checked090 verifiedA7L_A090 s hs⟩)
lemma cell091 : Sweep system tests HasRoutes patch091 patch091 := by
  apply Sweep.cell checked091
  intro s hs
  exact Or.inr (⟨resolve checked091 verifiedA7R_A091 s hs,
    resolve checked091 verifiedA7S_A091 s hs,
    resolve checked091 verifiedA7L_A091 s hs⟩)
lemma cell092 : Sweep system tests HasRoutes patch092 patch092 := by
  apply Sweep.cell checked092
  intro s hs
  exact Or.inr (⟨resolve checked092 verifiedA7R_A092 s hs,
    resolve checked092 verifiedA7S_A092 s hs,
    resolve checked092 verifiedA7L_A092 s hs⟩)
lemma cell093 : Sweep system tests HasRoutes patch093 patch093 := by
  apply Sweep.cell checked093
  intro s hs
  exact Or.inr (⟨resolve checked093 verifiedA7R_A093 s hs,
    resolve checked093 verifiedA7S_A093 s hs,
    resolve checked093 verifiedA7L_A093 s hs⟩)
lemma cell094 : Sweep system tests HasRoutes patch094 patch094 := by
  apply Sweep.cell checked094
  intro s hs
  exact Or.inr (⟨resolve checked094 verifiedA7R_A094 s hs,
    resolve checked094 verifiedA7S_A094 s hs,
    resolve checked094 verifiedA7L_A094 s hs⟩)
lemma cell095 : Sweep system tests HasRoutes patch095 patch095 := by
  apply Sweep.cell checked095
  intro s hs
  exact Or.inr (⟨resolve checked095 verifiedA7R_A095 s hs,
    resolve checked095 verifiedA7S_A095 s hs,
    resolve checked095 verifiedA7L_A095 s hs⟩)
lemma cell096 : Sweep system tests HasRoutes patch096 patch096 := by
  apply Sweep.cell checked096
  intro s hs
  exact Or.inr (⟨resolve checked096 verifiedA7R_A096 s hs,
    resolve checked096 verifiedA7S_A096 s hs,
    resolve checked096 verifiedA7L_A096 s hs⟩)
lemma cell097 : Sweep system tests HasRoutes patch097 patch097 := by
  apply Sweep.cell checked097
  intro s hs
  exact Or.inr (⟨resolve checked097 verifiedA7R_A097 s hs,
    resolve checked097 verifiedA7S_A097 s hs,
    resolve checked097 verifiedA7L_A097 s hs⟩)
lemma cell098 : Sweep system tests HasRoutes patch098 patch098 := by
  apply Sweep.cell checked098
  intro s hs
  exact Or.inr (⟨resolve checked098 verifiedA7R_A098 s hs,
    resolve checked098 verifiedA7S_A098 s hs,
    resolve checked098 verifiedA7L_A098 s hs⟩)
lemma cell099 : Sweep system tests HasRoutes patch099 patch099 := by
  apply Sweep.cell checked099
  intro s hs
  exact Or.inr (⟨resolve checked099 verifiedA7R_A099 s hs,
    resolve checked099 verifiedA7S_A099 s hs,
    resolve checked099 verifiedA7L_A099 s hs⟩)
lemma cell100 : Sweep system tests HasRoutes patch100 patch100 := by
  apply Sweep.cell checked100
  intro s hs
  exact Or.inr (⟨resolve checked100 verifiedA7R_A100 s hs,
    resolve checked100 verifiedA7S_A100 s hs,
    resolve checked100 verifiedA7L_A100 s hs⟩)
lemma cell101 : Sweep system tests HasRoutes patch101 patch101 := by
  apply Sweep.cell checked101
  intro s hs
  exact Or.inr (⟨resolve checked101 verifiedA7R_A101 s hs,
    resolve checked101 verifiedA7S_A101 s hs,
    resolve checked101 verifiedA7L_A101 s hs⟩)
lemma cell102 : Sweep system tests HasRoutes patch102 patch102 := by
  apply Sweep.cell checked102
  intro s hs
  exact Or.inr (⟨resolve checked102 verifiedA7R_A102 s hs,
    resolve checked102 verifiedA7S_A102 s hs,
    resolve checked102 verifiedA7L_A102 s hs⟩)
lemma cell103 : Sweep system tests HasRoutes patch103 patch103 := by
  apply Sweep.cell checked103
  intro s hs
  exact Or.inr (⟨resolve checked103 verifiedA7R_A103 s hs,
    resolve checked103 verifiedA7S_A103 s hs,
    resolve checked103 verifiedA7L_A103 s hs⟩)
lemma cell104 : Sweep system tests HasRoutes patch104 patch104 := by
  apply Sweep.cell checked104
  intro s hs
  exact Or.inr (⟨resolve checked104 verifiedA7R_A104 s hs,
    resolve checked104 verifiedA7S_A104 s hs,
    resolve checked104 verifiedA7L_A104 s hs⟩)
lemma cell105 : Sweep system tests HasRoutes patch105 patch105 := by
  apply Sweep.cell checked105
  intro s hs
  exact Or.inr (⟨resolve checked105 verifiedA7R_A105 s hs,
    resolve checked105 verifiedA7S_A105 s hs,
    resolve checked105 verifiedA7L_A105 s hs⟩)
lemma cell106 : Sweep system tests HasRoutes patch106 patch106 := by
  apply Sweep.cell checked106
  intro s hs
  exact Or.inr (⟨resolve checked106 verifiedA7R_A106 s hs,
    resolve checked106 verifiedA7S_A106 s hs,
    resolve checked106 verifiedA7L_A106 s hs⟩)
lemma cell107 : Sweep system tests HasRoutes patch107 patch107 := by
  apply Sweep.cell checked107
  intro s hs
  exact Or.inr (⟨resolve checked107 verifiedA7R_A107 s hs,
    resolve checked107 verifiedA7S_A107 s hs,
    resolve checked107 verifiedA7L_A107 s hs⟩)
lemma cell108 : Sweep system tests HasRoutes patch108 patch108 := by
  apply Sweep.cell checked108
  intro s hs
  exact Or.inr (⟨resolve checked108 verifiedA7R_A108 s hs,
    resolve checked108 verifiedA7S_A108 s hs,
    resolve checked108 verifiedA7L_A108 s hs⟩)
lemma cell109 : Sweep system tests HasRoutes patch109 patch109 := by
  apply Sweep.cell checked109
  intro s hs
  exact Or.inr (⟨resolve checked109 verifiedA7R_A109 s hs,
    resolve checked109 verifiedA7S_A109 s hs,
    resolve checked109 verifiedA7L_A109 s hs⟩)
lemma cell110 : Sweep system tests HasRoutes patch110 patch110 := by
  apply Sweep.cell checked110
  intro s hs
  exact Or.inr (⟨resolve checked110 verifiedA7R_A110 s hs,
    resolve checked110 verifiedA7S_A110 s hs,
    resolve checked110 verifiedA7L_A110 s hs⟩)
lemma cell111 : Sweep system tests HasRoutes patch111 patch111 := by
  apply Sweep.cell checked111
  intro s hs
  exact Or.inr (⟨resolve checked111 verifiedA7R_A111 s hs,
    resolve checked111 verifiedA7S_A111 s hs,
    resolve checked111 verifiedA7L_A111 s hs⟩)
lemma cell112 : Sweep system tests HasRoutes patch112 patch112 := by
  apply Sweep.cell checked112
  intro s hs
  exact Or.inr (⟨resolve checked112 verifiedA7R_A112 s hs,
    resolve checked112 verifiedA7S_A112 s hs,
    resolve checked112 verifiedA7L_A112 s hs⟩)
lemma cell113 : Sweep system tests HasRoutes patch113 patch113 := by
  apply Sweep.cell checked113
  intro s hs
  exact Or.inr (⟨resolve checked113 verifiedA7R_A113 s hs,
    resolve checked113 verifiedA7S_A113 s hs,
    resolve checked113 verifiedA7L_A113 s hs⟩)
lemma cell114 : Sweep system tests HasRoutes patch114 patch114 := by
  apply Sweep.cell checked114
  intro s hs
  exact Or.inr (⟨resolve checked114 verifiedA7R_A114 s hs,
    resolve checked114 verifiedA7S_A114 s hs,
    resolve checked114 verifiedA7L_A114 s hs⟩)
lemma cell115 : Sweep system tests HasRoutes patch115 patch115 := by
  apply Sweep.cell checked115
  intro s hs
  exact Or.inr (⟨resolve checked115 verifiedA7R_A115 s hs,
    resolve checked115 verifiedA7S_A115 s hs,
    resolve checked115 verifiedA7L_A115 s hs⟩)
lemma cell116 : Sweep system tests HasRoutes patch116 patch116 := by
  apply Sweep.cell checked116
  intro s hs
  exact Or.inr (⟨resolve checked116 verifiedA7R_A116 s hs,
    resolve checked116 verifiedA7S_A116 s hs,
    resolve checked116 verifiedA7L_A116 s hs⟩)
lemma cell117 : Sweep system tests HasRoutes patch117 patch117 := by
  apply Sweep.cell checked117
  intro s hs
  exact Or.inr (⟨resolve checked117 verifiedA7R_A117 s hs,
    resolve checked117 verifiedA7S_A117 s hs,
    resolve checked117 verifiedA7L_A117 s hs⟩)
lemma cell118 : Sweep system tests HasRoutes patch118 patch118 := by
  apply Sweep.cell checked118
  intro s hs
  exact Or.inr (⟨resolve checked118 verifiedA7R_A118 s hs,
    resolve checked118 verifiedA7S_A118 s hs,
    resolve checked118 verifiedA7L_A118 s hs⟩)
lemma cell119 : Sweep system tests HasRoutes patch119 patch119 := by
  apply Sweep.cell checked119
  intro s hs
  exact Or.inr (⟨resolve checked119 verifiedA7R_A119 s hs,
    resolve checked119 verifiedA7S_A119 s hs,
    resolve checked119 verifiedA7L_A119 s hs⟩)
lemma cell120 : Sweep system tests HasRoutes patch120 patch120 := by
  apply Sweep.cell checked120
  intro s hs
  exact Or.inr (⟨resolve checked120 verifiedA7R_A120 s hs,
    resolve checked120 verifiedA7S_A120 s hs,
    resolve checked120 verifiedA7L_A120 s hs⟩)
lemma cell121 : Sweep system tests HasRoutes patch121 patch121 := by
  apply Sweep.cell checked121
  intro s hs
  exact Or.inr (⟨resolve checked121 verifiedA7R_A121 s hs,
    resolve checked121 verifiedA7S_A121 s hs,
    resolve checked121 verifiedA7L_A121 s hs⟩)
lemma cell122 : Sweep system tests HasRoutes patch122 patch122 := by
  apply Sweep.cell checked122
  intro s hs
  exact Or.inr (⟨resolve checked122 verifiedA7R_A122 s hs,
    resolve checked122 verifiedA7S_A122 s hs,
    resolve checked122 verifiedA7L_A122 s hs⟩)
lemma cell123 : Sweep system tests HasRoutes patch123 patch123 := by
  apply Sweep.cell checked123
  intro s hs
  exact Or.inr (⟨resolve checked123 verifiedA7R_A123 s hs,
    resolve checked123 verifiedA7S_A123 s hs,
    resolve checked123 verifiedA7L_A123 s hs⟩)
lemma cell124 : Sweep system tests HasRoutes patch124 patch124 := by
  apply Sweep.cell checked124
  intro s hs
  exact Or.inr (⟨resolve checked124 verifiedA7R_A124 s hs,
    resolve checked124 verifiedA7S_A124 s hs,
    resolve checked124 verifiedA7L_A124 s hs⟩)
lemma cell125 : Sweep system tests HasRoutes patch125 patch125 := by
  apply Sweep.cell checked125
  intro s hs
  exact Or.inr (⟨resolve checked125 verifiedA7R_A125 s hs,
    resolve checked125 verifiedA7S_A125 s hs,
    resolve checked125 verifiedA7L_A125 s hs⟩)
lemma cell126 : Sweep system tests HasRoutes patch126 patch126 := by
  apply Sweep.cell checked126
  intro s hs
  exact Or.inr (⟨resolve checked126 verifiedA7R_A126 s hs,
    resolve checked126 verifiedA7S_A126 s hs,
    resolve checked126 verifiedA7L_A126 s hs⟩)
lemma cell127 : Sweep system tests HasRoutes patch127 patch127 := by
  apply Sweep.cell checked127
  intro s hs
  exact Or.inr (⟨resolve checked127 verifiedA7R_A127 s hs,
    resolve checked127 verifiedA7S_A127 s hs,
    resolve checked127 verifiedA7L_A127 s hs⟩)
lemma cell128 : Sweep system tests HasRoutes patch128 patch128 := by
  apply Sweep.cell checked128
  intro s hs
  exact Or.inr (⟨resolve checked128 verifiedA7R_A128 s hs,
    resolve checked128 verifiedA7S_A128 s hs,
    resolve checked128 verifiedA7L_A128 s hs⟩)
lemma cell129 : Sweep system tests HasRoutes patch129 patch129 := by
  apply Sweep.cell checked129
  intro s hs
  exact Or.inr (⟨resolve checked129 verifiedA7R_A129 s hs,
    resolve checked129 verifiedA7S_A129 s hs,
    resolve checked129 verifiedA7L_A129 s hs⟩)
lemma cell130 : Sweep system tests HasRoutes patch130 patch130 := by
  apply Sweep.cell checked130
  intro s hs
  exact Or.inr (⟨resolve checked130 verifiedA7R_A130 s hs,
    resolve checked130 verifiedA7S_A130 s hs,
    resolve checked130 verifiedA7L_A130 s hs⟩)
lemma cell131 : Sweep system tests HasRoutes patch131 patch131 := by
  apply Sweep.cell checked131
  intro s hs
  exact Or.inr (⟨resolve checked131 verifiedA7R_A131 s hs,
    resolve checked131 verifiedA7S_A131 s hs,
    resolve checked131 verifiedA7L_A131 s hs⟩)
lemma cell132 : Sweep system tests HasRoutes patch132 patch132 := by
  apply Sweep.cell checked132
  intro s hs
  exact Or.inr (⟨resolve checked132 verifiedA7R_A132 s hs,
    resolve checked132 verifiedA7S_A132 s hs,
    resolve checked132 verifiedA7L_A132 s hs⟩)
lemma cell133 : Sweep system tests HasRoutes patch133 patch133 := by
  apply Sweep.cell checked133
  intro s hs
  exact Or.inr (⟨resolve checked133 verifiedA7R_A133 s hs,
    resolve checked133 verifiedA7S_A133 s hs,
    resolve checked133 verifiedA7L_A133 s hs⟩)
lemma cell134 : Sweep system tests HasRoutes patch134 patch134 := by
  apply Sweep.cell checked134
  intro s hs
  exact Or.inr (⟨resolve checked134 verifiedA7R_A134 s hs,
    resolve checked134 verifiedA7S_A134 s hs,
    resolve checked134 verifiedA7L_A134 s hs⟩)
lemma cell135 : Sweep system tests HasRoutes patch135 patch135 := by
  apply Sweep.cell checked135
  intro s hs
  exact Or.inr (⟨resolve checked135 verifiedA7R_A135 s hs,
    resolve checked135 verifiedA7S_A135 s hs,
    resolve checked135 verifiedA7L_A135 s hs⟩)
lemma cell136 : Sweep system tests HasRoutes patch136 patch136 := by
  apply Sweep.cell checked136
  intro s hs
  exact Or.inr (⟨resolve checked136 verifiedA7R_A136 s hs,
    resolve checked136 verifiedA7S_A136 s hs,
    resolve checked136 verifiedA7L_A136 s hs⟩)
lemma cell137 : Sweep system tests HasRoutes patch137 patch137 := by
  apply Sweep.cell checked137
  intro s hs
  exact Or.inr (⟨resolve checked137 verifiedA7R_A137 s hs,
    resolve checked137 verifiedA7S_A137 s hs,
    resolve checked137 verifiedA7L_A137 s hs⟩)
lemma cell138 : Sweep system tests HasRoutes patch138 patch138 := by
  apply Sweep.cell checked138
  intro s hs
  exact Or.inr (⟨resolve checked138 verifiedA7R_A138 s hs,
    resolve checked138 verifiedA7S_A138 s hs,
    resolve checked138 verifiedA7L_A138 s hs⟩)
lemma cell139 : Sweep system tests HasRoutes patch139 patch139 := by
  apply Sweep.cell checked139
  intro s hs
  exact Or.inr (⟨resolve checked139 verifiedA7R_A139 s hs,
    resolve checked139 verifiedA7S_A139 s hs,
    resolve checked139 verifiedA7L_A139 s hs⟩)
lemma cell140 : Sweep system tests HasRoutes patch140 patch140 := by
  apply Sweep.cell checked140
  intro s hs
  exact Or.inr (⟨resolve checked140 verifiedA7R_A140 s hs,
    resolve checked140 verifiedA7S_A140 s hs,
    resolve checked140 verifiedA7L_A140 s hs⟩)
lemma cell141 : Sweep system tests HasRoutes patch141 patch141 := by
  apply Sweep.cell checked141
  intro s hs
  exact Or.inr (⟨resolve checked141 verifiedA7R_A141 s hs,
    resolve checked141 verifiedA7S_A141 s hs,
    resolve checked141 verifiedA7L_A141 s hs⟩)
lemma cell142 : Sweep system tests HasRoutes patch142 patch142 := by
  apply Sweep.cell checked142
  intro s hs
  exact Or.inr (⟨resolve checked142 verifiedA7R_A142 s hs,
    resolve checked142 verifiedA7S_A142 s hs,
    resolve checked142 verifiedA7L_A142 s hs⟩)
lemma cell143 : Sweep system tests HasRoutes patch143 patch143 := by
  apply Sweep.cell checked143
  intro s hs
  exact Or.inr (⟨resolve checked143 verifiedA7R_A143 s hs,
    resolve checked143 verifiedA7S_A143 s hs,
    resolve checked143 verifiedA7L_A143 s hs⟩)
lemma cell144 : Sweep system tests HasRoutes patch144 patch144 := by
  apply Sweep.cell checked144
  intro s hs
  exact Or.inr (⟨resolve checked144 verifiedA7R_A144 s hs,
    resolve checked144 verifiedA7S_A144 s hs,
    resolve checked144 verifiedA7L_A144 s hs⟩)
lemma cell145 : Sweep system tests HasRoutes patch145 patch145 := by
  apply Sweep.cell checked145
  intro s hs
  exact Or.inr (⟨resolve checked145 verifiedA7R_A145 s hs,
    resolve checked145 verifiedA7S_A145 s hs,
    resolve checked145 verifiedA7L_A145 s hs⟩)
lemma cell146 : Sweep system tests HasRoutes patch146 patch146 := by
  apply Sweep.cell checked146
  intro s hs
  exact Or.inr (⟨resolve checked146 verifiedA7R_A146 s hs,
    resolve checked146 verifiedA7S_A146 s hs,
    resolve checked146 verifiedA7L_A146 s hs⟩)
lemma cell147 : Sweep system tests HasRoutes patch147 patch147 := by
  apply Sweep.cell checked147
  intro s hs
  exact Or.inr (⟨resolve checked147 verifiedA7R_A147 s hs,
    resolve checked147 verifiedA7S_A147 s hs,
    resolve checked147 verifiedA7L_A147 s hs⟩)
lemma cell148 : Sweep system tests HasRoutes patch148 patch148 := by
  apply Sweep.cell checked148
  intro s hs
  exact Or.inr (⟨resolve checked148 verifiedA7R_A148 s hs,
    resolve checked148 verifiedA7S_A148 s hs,
    resolve checked148 verifiedA7L_A148 s hs⟩)
lemma cell149 : Sweep system tests HasRoutes patch149 patch149 := by
  apply Sweep.cell checked149
  intro s hs
  exact Or.inr (⟨resolve checked149 verifiedA7R_A149 s hs,
    resolve checked149 verifiedA7S_A149 s hs,
    resolve checked149 verifiedA7L_A149 s hs⟩)
lemma cell150 : Sweep system tests HasRoutes patch150 patch150 := by
  apply Sweep.cell checked150
  intro s hs
  exact Or.inr (⟨resolve checked150 verifiedA7R_A150 s hs,
    resolve checked150 verifiedA7S_A150 s hs,
    resolve checked150 verifiedA7L_A150 s hs⟩)
lemma cell151 : Sweep system tests HasRoutes patch151 patch151 := by
  apply Sweep.cell checked151
  intro s hs
  exact Or.inr (⟨resolve checked151 verifiedA7R_A151 s hs,
    resolve checked151 verifiedA7S_A151 s hs,
    resolve checked151 verifiedA7L_A151 s hs⟩)
lemma cell152 : Sweep system tests HasRoutes patch152 patch152 := by
  apply Sweep.cell checked152
  intro s hs
  exact Or.inr (⟨resolve checked152 verifiedA7R_A152 s hs,
    resolve checked152 verifiedA7S_A152 s hs,
    resolve checked152 verifiedA7L_A152 s hs⟩)
lemma cell153 : Sweep system tests HasRoutes patch153 patch153 := by
  apply Sweep.cell checked153
  intro s hs
  exact Or.inr (⟨resolve checked153 verifiedA7R_A153 s hs,
    resolve checked153 verifiedA7S_A153 s hs,
    resolve checked153 verifiedA7L_A153 s hs⟩)
lemma cell154 : Sweep system tests HasRoutes patch154 patch154 := by
  apply Sweep.cell checked154
  intro s hs
  exact Or.inr (⟨resolve checked154 verifiedA7R_A154 s hs,
    resolve checked154 verifiedA7S_A154 s hs,
    resolve checked154 verifiedA7L_A154 s hs⟩)
lemma cell155 : Sweep system tests HasRoutes patch155 patch155 := by
  apply Sweep.cell checked155
  intro s hs
  exact Or.inr (⟨resolve checked155 verifiedA7R_A155 s hs,
    resolve checked155 verifiedA7S_A155 s hs,
    resolve checked155 verifiedA7L_A155 s hs⟩)
lemma cell156 : Sweep system tests HasRoutes patch156 patch156 := by
  apply Sweep.cell checked156
  intro s hs
  exact Or.inr (⟨resolve checked156 verifiedA7R_A156 s hs,
    resolve checked156 verifiedA7S_A156 s hs,
    resolve checked156 verifiedA7L_A156 s hs⟩)
lemma cell157 : Sweep system tests HasRoutes patch157 patch157 := by
  apply Sweep.cell checked157
  intro s hs
  exact Or.inr (⟨resolve checked157 verifiedA7R_A157 s hs,
    resolve checked157 verifiedA7S_A157 s hs,
    resolve checked157 verifiedA7L_A157 s hs⟩)
lemma cell158 : Sweep system tests HasRoutes patch158 patch158 := by
  apply Sweep.cell checked158
  intro s hs
  exact Or.inr (⟨resolve checked158 verifiedA7R_A158 s hs,
    resolve checked158 verifiedA7S_A158 s hs,
    resolve checked158 verifiedA7L_A158 s hs⟩)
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
lemma flow005_007 : Sweep system tests HasRoutes patch005 patch007 :=
  Sweep.join flow005_006 cell007 (by unfold Patch.touches;decide +kernel) edge006
lemma flow008_009 : Sweep system tests HasRoutes patch008 patch009 :=
  Sweep.join cell008 cell009 (by unfold Patch.touches;decide +kernel) edge008
lemma flow005_009 : Sweep system tests HasRoutes patch005 patch009 :=
  Sweep.join flow005_007 flow008_009 (by unfold Patch.touches;decide +kernel) edge007
lemma flow000_009 : Sweep system tests HasRoutes patch000 patch009 :=
  Sweep.join flow000_004 flow005_009 (by unfold Patch.touches;decide +kernel) edge004
lemma flow010_011 : Sweep system tests HasRoutes patch010 patch011 :=
  Sweep.join cell010 cell011 (by unfold Patch.touches;decide +kernel) edge010
lemma flow010_012 : Sweep system tests HasRoutes patch010 patch012 :=
  Sweep.join flow010_011 cell012 (by unfold Patch.touches;decide +kernel) edge011
lemma flow013_014 : Sweep system tests HasRoutes patch013 patch014 :=
  Sweep.join cell013 cell014 (by unfold Patch.touches;decide +kernel) edge013
lemma flow010_014 : Sweep system tests HasRoutes patch010 patch014 :=
  Sweep.join flow010_012 flow013_014 (by unfold Patch.touches;decide +kernel) edge012
lemma flow015_016 : Sweep system tests HasRoutes patch015 patch016 :=
  Sweep.join cell015 cell016 (by unfold Patch.touches;decide +kernel) edge015
lemma flow015_017 : Sweep system tests HasRoutes patch015 patch017 :=
  Sweep.join flow015_016 cell017 (by unfold Patch.touches;decide +kernel) edge016
lemma flow018_019 : Sweep system tests HasRoutes patch018 patch019 :=
  Sweep.join cell018 cell019 (by unfold Patch.touches;decide +kernel) edge018
lemma flow015_019 : Sweep system tests HasRoutes patch015 patch019 :=
  Sweep.join flow015_017 flow018_019 (by unfold Patch.touches;decide +kernel) edge017
lemma flow010_019 : Sweep system tests HasRoutes patch010 patch019 :=
  Sweep.join flow010_014 flow015_019 (by unfold Patch.touches;decide +kernel) edge014
lemma flow000_019 : Sweep system tests HasRoutes patch000 patch019 :=
  Sweep.join flow000_009 flow010_019 (by unfold Patch.touches;decide +kernel) edge009
lemma flow020_021 : Sweep system tests HasRoutes patch020 patch021 :=
  Sweep.join cell020 cell021 (by unfold Patch.touches;decide +kernel) edge020
lemma flow020_022 : Sweep system tests HasRoutes patch020 patch022 :=
  Sweep.join flow020_021 cell022 (by unfold Patch.touches;decide +kernel) edge021
lemma flow023_024 : Sweep system tests HasRoutes patch023 patch024 :=
  Sweep.join cell023 cell024 (by unfold Patch.touches;decide +kernel) edge023
lemma flow020_024 : Sweep system tests HasRoutes patch020 patch024 :=
  Sweep.join flow020_022 flow023_024 (by unfold Patch.touches;decide +kernel) edge022
lemma flow025_026 : Sweep system tests HasRoutes patch025 patch026 :=
  Sweep.join cell025 cell026 (by unfold Patch.touches;decide +kernel) edge025
lemma flow025_027 : Sweep system tests HasRoutes patch025 patch027 :=
  Sweep.join flow025_026 cell027 (by unfold Patch.touches;decide +kernel) edge026
lemma flow028_029 : Sweep system tests HasRoutes patch028 patch029 :=
  Sweep.join cell028 cell029 (by unfold Patch.touches;decide +kernel) edge028
lemma flow025_029 : Sweep system tests HasRoutes patch025 patch029 :=
  Sweep.join flow025_027 flow028_029 (by unfold Patch.touches;decide +kernel) edge027
lemma flow020_029 : Sweep system tests HasRoutes patch020 patch029 :=
  Sweep.join flow020_024 flow025_029 (by unfold Patch.touches;decide +kernel) edge024
lemma flow030_031 : Sweep system tests HasRoutes patch030 patch031 :=
  Sweep.join cell030 cell031 (by unfold Patch.touches;decide +kernel) edge030
lemma flow030_032 : Sweep system tests HasRoutes patch030 patch032 :=
  Sweep.join flow030_031 cell032 (by unfold Patch.touches;decide +kernel) edge031
lemma flow033_034 : Sweep system tests HasRoutes patch033 patch034 :=
  Sweep.join cell033 cell034 (by unfold Patch.touches;decide +kernel) edge033
lemma flow030_034 : Sweep system tests HasRoutes patch030 patch034 :=
  Sweep.join flow030_032 flow033_034 (by unfold Patch.touches;decide +kernel) edge032
lemma flow035_036 : Sweep system tests HasRoutes patch035 patch036 :=
  Sweep.join cell035 cell036 (by unfold Patch.touches;decide +kernel) edge035
lemma flow035_037 : Sweep system tests HasRoutes patch035 patch037 :=
  Sweep.join flow035_036 cell037 (by unfold Patch.touches;decide +kernel) edge036
lemma flow038_039 : Sweep system tests HasRoutes patch038 patch039 :=
  Sweep.join cell038 cell039 (by unfold Patch.touches;decide +kernel) edge038
lemma flow035_039 : Sweep system tests HasRoutes patch035 patch039 :=
  Sweep.join flow035_037 flow038_039 (by unfold Patch.touches;decide +kernel) edge037
lemma flow030_039 : Sweep system tests HasRoutes patch030 patch039 :=
  Sweep.join flow030_034 flow035_039 (by unfold Patch.touches;decide +kernel) edge034
lemma flow020_039 : Sweep system tests HasRoutes patch020 patch039 :=
  Sweep.join flow020_029 flow030_039 (by unfold Patch.touches;decide +kernel) edge029
lemma flow000_039 : Sweep system tests HasRoutes patch000 patch039 :=
  Sweep.join flow000_019 flow020_039 (by unfold Patch.touches;decide +kernel) edge019
lemma flow040_041 : Sweep system tests HasRoutes patch040 patch041 :=
  Sweep.join cell040 cell041 (by unfold Patch.touches;decide +kernel) edge040
lemma flow040_042 : Sweep system tests HasRoutes patch040 patch042 :=
  Sweep.join flow040_041 cell042 (by unfold Patch.touches;decide +kernel) edge041
lemma flow043_044 : Sweep system tests HasRoutes patch043 patch044 :=
  Sweep.join cell043 cell044 (by unfold Patch.touches;decide +kernel) edge043
lemma flow040_044 : Sweep system tests HasRoutes patch040 patch044 :=
  Sweep.join flow040_042 flow043_044 (by unfold Patch.touches;decide +kernel) edge042
lemma flow045_046 : Sweep system tests HasRoutes patch045 patch046 :=
  Sweep.join cell045 cell046 (by unfold Patch.touches;decide +kernel) edge045
lemma flow045_047 : Sweep system tests HasRoutes patch045 patch047 :=
  Sweep.join flow045_046 cell047 (by unfold Patch.touches;decide +kernel) edge046
lemma flow048_049 : Sweep system tests HasRoutes patch048 patch049 :=
  Sweep.join cell048 cell049 (by unfold Patch.touches;decide +kernel) edge048
lemma flow045_049 : Sweep system tests HasRoutes patch045 patch049 :=
  Sweep.join flow045_047 flow048_049 (by unfold Patch.touches;decide +kernel) edge047
lemma flow040_049 : Sweep system tests HasRoutes patch040 patch049 :=
  Sweep.join flow040_044 flow045_049 (by unfold Patch.touches;decide +kernel) edge044
lemma flow050_051 : Sweep system tests HasRoutes patch050 patch051 :=
  Sweep.join cell050 cell051 (by unfold Patch.touches;decide +kernel) edge050
lemma flow050_052 : Sweep system tests HasRoutes patch050 patch052 :=
  Sweep.join flow050_051 cell052 (by unfold Patch.touches;decide +kernel) edge051
lemma flow053_054 : Sweep system tests HasRoutes patch053 patch054 :=
  Sweep.join cell053 cell054 (by unfold Patch.touches;decide +kernel) edge053
lemma flow050_054 : Sweep system tests HasRoutes patch050 patch054 :=
  Sweep.join flow050_052 flow053_054 (by unfold Patch.touches;decide +kernel) edge052
lemma flow055_056 : Sweep system tests HasRoutes patch055 patch056 :=
  Sweep.join cell055 cell056 (by unfold Patch.touches;decide +kernel) edge055
lemma flow055_057 : Sweep system tests HasRoutes patch055 patch057 :=
  Sweep.join flow055_056 cell057 (by unfold Patch.touches;decide +kernel) edge056
lemma flow058_059 : Sweep system tests HasRoutes patch058 patch059 :=
  Sweep.join cell058 cell059 (by unfold Patch.touches;decide +kernel) edge058
lemma flow055_059 : Sweep system tests HasRoutes patch055 patch059 :=
  Sweep.join flow055_057 flow058_059 (by unfold Patch.touches;decide +kernel) edge057
lemma flow050_059 : Sweep system tests HasRoutes patch050 patch059 :=
  Sweep.join flow050_054 flow055_059 (by unfold Patch.touches;decide +kernel) edge054
lemma flow040_059 : Sweep system tests HasRoutes patch040 patch059 :=
  Sweep.join flow040_049 flow050_059 (by unfold Patch.touches;decide +kernel) edge049
lemma flow060_061 : Sweep system tests HasRoutes patch060 patch061 :=
  Sweep.join cell060 cell061 (by unfold Patch.touches;decide +kernel) edge060
lemma flow060_062 : Sweep system tests HasRoutes patch060 patch062 :=
  Sweep.join flow060_061 cell062 (by unfold Patch.touches;decide +kernel) edge061
lemma flow063_064 : Sweep system tests HasRoutes patch063 patch064 :=
  Sweep.join cell063 cell064 (by unfold Patch.touches;decide +kernel) edge063
lemma flow060_064 : Sweep system tests HasRoutes patch060 patch064 :=
  Sweep.join flow060_062 flow063_064 (by unfold Patch.touches;decide +kernel) edge062
lemma flow065_066 : Sweep system tests HasRoutes patch065 patch066 :=
  Sweep.join cell065 cell066 (by unfold Patch.touches;decide +kernel) edge065
lemma flow065_067 : Sweep system tests HasRoutes patch065 patch067 :=
  Sweep.join flow065_066 cell067 (by unfold Patch.touches;decide +kernel) edge066
lemma flow068_069 : Sweep system tests HasRoutes patch068 patch069 :=
  Sweep.join cell068 cell069 (by unfold Patch.touches;decide +kernel) edge068
lemma flow065_069 : Sweep system tests HasRoutes patch065 patch069 :=
  Sweep.join flow065_067 flow068_069 (by unfold Patch.touches;decide +kernel) edge067
lemma flow060_069 : Sweep system tests HasRoutes patch060 patch069 :=
  Sweep.join flow060_064 flow065_069 (by unfold Patch.touches;decide +kernel) edge064
lemma flow070_071 : Sweep system tests HasRoutes patch070 patch071 :=
  Sweep.join cell070 cell071 (by unfold Patch.touches;decide +kernel) edge070
lemma flow070_072 : Sweep system tests HasRoutes patch070 patch072 :=
  Sweep.join flow070_071 cell072 (by unfold Patch.touches;decide +kernel) edge071
lemma flow073_074 : Sweep system tests HasRoutes patch073 patch074 :=
  Sweep.join cell073 cell074 (by unfold Patch.touches;decide +kernel) edge073
lemma flow070_074 : Sweep system tests HasRoutes patch070 patch074 :=
  Sweep.join flow070_072 flow073_074 (by unfold Patch.touches;decide +kernel) edge072
lemma flow075_076 : Sweep system tests HasRoutes patch075 patch076 :=
  Sweep.join cell075 cell076 (by unfold Patch.touches;decide +kernel) edge075
lemma flow075_077 : Sweep system tests HasRoutes patch075 patch077 :=
  Sweep.join flow075_076 cell077 (by unfold Patch.touches;decide +kernel) edge076
lemma flow078_079 : Sweep system tests HasRoutes patch078 patch079 :=
  Sweep.join cell078 cell079 (by unfold Patch.touches;decide +kernel) edge078
lemma flow075_079 : Sweep system tests HasRoutes patch075 patch079 :=
  Sweep.join flow075_077 flow078_079 (by unfold Patch.touches;decide +kernel) edge077
lemma flow070_079 : Sweep system tests HasRoutes patch070 patch079 :=
  Sweep.join flow070_074 flow075_079 (by unfold Patch.touches;decide +kernel) edge074
lemma flow060_079 : Sweep system tests HasRoutes patch060 patch079 :=
  Sweep.join flow060_069 flow070_079 (by unfold Patch.touches;decide +kernel) edge069
lemma flow040_079 : Sweep system tests HasRoutes patch040 patch079 :=
  Sweep.join flow040_059 flow060_079 (by unfold Patch.touches;decide +kernel) edge059
lemma flow000_079 : Sweep system tests HasRoutes patch000 patch079 :=
  Sweep.join flow000_039 flow040_079 (by unfold Patch.touches;decide +kernel) edge039
lemma flow080_081 : Sweep system tests HasRoutes patch080 patch081 :=
  Sweep.join cell080 cell081 (by unfold Patch.touches;decide +kernel) edge080
lemma flow080_082 : Sweep system tests HasRoutes patch080 patch082 :=
  Sweep.join flow080_081 cell082 (by unfold Patch.touches;decide +kernel) edge081
lemma flow083_084 : Sweep system tests HasRoutes patch083 patch084 :=
  Sweep.join cell083 cell084 (by unfold Patch.touches;decide +kernel) edge083
lemma flow080_084 : Sweep system tests HasRoutes patch080 patch084 :=
  Sweep.join flow080_082 flow083_084 (by unfold Patch.touches;decide +kernel) edge082
lemma flow085_086 : Sweep system tests HasRoutes patch085 patch086 :=
  Sweep.join cell085 cell086 (by unfold Patch.touches;decide +kernel) edge085
lemma flow085_087 : Sweep system tests HasRoutes patch085 patch087 :=
  Sweep.join flow085_086 cell087 (by unfold Patch.touches;decide +kernel) edge086
lemma flow088_089 : Sweep system tests HasRoutes patch088 patch089 :=
  Sweep.join cell088 cell089 (by unfold Patch.touches;decide +kernel) edge088
lemma flow085_089 : Sweep system tests HasRoutes patch085 patch089 :=
  Sweep.join flow085_087 flow088_089 (by unfold Patch.touches;decide +kernel) edge087
lemma flow080_089 : Sweep system tests HasRoutes patch080 patch089 :=
  Sweep.join flow080_084 flow085_089 (by unfold Patch.touches;decide +kernel) edge084
lemma flow090_091 : Sweep system tests HasRoutes patch090 patch091 :=
  Sweep.join cell090 cell091 (by unfold Patch.touches;decide +kernel) edge090
lemma flow090_092 : Sweep system tests HasRoutes patch090 patch092 :=
  Sweep.join flow090_091 cell092 (by unfold Patch.touches;decide +kernel) edge091
lemma flow093_094 : Sweep system tests HasRoutes patch093 patch094 :=
  Sweep.join cell093 cell094 (by unfold Patch.touches;decide +kernel) edge093
lemma flow090_094 : Sweep system tests HasRoutes patch090 patch094 :=
  Sweep.join flow090_092 flow093_094 (by unfold Patch.touches;decide +kernel) edge092
lemma flow095_096 : Sweep system tests HasRoutes patch095 patch096 :=
  Sweep.join cell095 cell096 (by unfold Patch.touches;decide +kernel) edge095
lemma flow095_097 : Sweep system tests HasRoutes patch095 patch097 :=
  Sweep.join flow095_096 cell097 (by unfold Patch.touches;decide +kernel) edge096
lemma flow098_099 : Sweep system tests HasRoutes patch098 patch099 :=
  Sweep.join cell098 cell099 (by unfold Patch.touches;decide +kernel) edge098
lemma flow095_099 : Sweep system tests HasRoutes patch095 patch099 :=
  Sweep.join flow095_097 flow098_099 (by unfold Patch.touches;decide +kernel) edge097
lemma flow090_099 : Sweep system tests HasRoutes patch090 patch099 :=
  Sweep.join flow090_094 flow095_099 (by unfold Patch.touches;decide +kernel) edge094
lemma flow080_099 : Sweep system tests HasRoutes patch080 patch099 :=
  Sweep.join flow080_089 flow090_099 (by unfold Patch.touches;decide +kernel) edge089
lemma flow100_101 : Sweep system tests HasRoutes patch100 patch101 :=
  Sweep.join cell100 cell101 (by unfold Patch.touches;decide +kernel) edge100
lemma flow100_102 : Sweep system tests HasRoutes patch100 patch102 :=
  Sweep.join flow100_101 cell102 (by unfold Patch.touches;decide +kernel) edge101
lemma flow103_104 : Sweep system tests HasRoutes patch103 patch104 :=
  Sweep.join cell103 cell104 (by unfold Patch.touches;decide +kernel) edge103
lemma flow100_104 : Sweep system tests HasRoutes patch100 patch104 :=
  Sweep.join flow100_102 flow103_104 (by unfold Patch.touches;decide +kernel) edge102
lemma flow105_106 : Sweep system tests HasRoutes patch105 patch106 :=
  Sweep.join cell105 cell106 (by unfold Patch.touches;decide +kernel) edge105
lemma flow105_107 : Sweep system tests HasRoutes patch105 patch107 :=
  Sweep.join flow105_106 cell107 (by unfold Patch.touches;decide +kernel) edge106
lemma flow108_109 : Sweep system tests HasRoutes patch108 patch109 :=
  Sweep.join cell108 cell109 (by unfold Patch.touches;decide +kernel) edge108
lemma flow105_109 : Sweep system tests HasRoutes patch105 patch109 :=
  Sweep.join flow105_107 flow108_109 (by unfold Patch.touches;decide +kernel) edge107
lemma flow100_109 : Sweep system tests HasRoutes patch100 patch109 :=
  Sweep.join flow100_104 flow105_109 (by unfold Patch.touches;decide +kernel) edge104
lemma flow110_111 : Sweep system tests HasRoutes patch110 patch111 :=
  Sweep.join cell110 cell111 (by unfold Patch.touches;decide +kernel) edge110
lemma flow110_112 : Sweep system tests HasRoutes patch110 patch112 :=
  Sweep.join flow110_111 cell112 (by unfold Patch.touches;decide +kernel) edge111
lemma flow113_114 : Sweep system tests HasRoutes patch113 patch114 :=
  Sweep.join cell113 cell114 (by unfold Patch.touches;decide +kernel) edge113
lemma flow110_114 : Sweep system tests HasRoutes patch110 patch114 :=
  Sweep.join flow110_112 flow113_114 (by unfold Patch.touches;decide +kernel) edge112
lemma flow115_116 : Sweep system tests HasRoutes patch115 patch116 :=
  Sweep.join cell115 cell116 (by unfold Patch.touches;decide +kernel) edge115
lemma flow115_117 : Sweep system tests HasRoutes patch115 patch117 :=
  Sweep.join flow115_116 cell117 (by unfold Patch.touches;decide +kernel) edge116
lemma flow118_119 : Sweep system tests HasRoutes patch118 patch119 :=
  Sweep.join cell118 cell119 (by unfold Patch.touches;decide +kernel) edge118
lemma flow115_119 : Sweep system tests HasRoutes patch115 patch119 :=
  Sweep.join flow115_117 flow118_119 (by unfold Patch.touches;decide +kernel) edge117
lemma flow110_119 : Sweep system tests HasRoutes patch110 patch119 :=
  Sweep.join flow110_114 flow115_119 (by unfold Patch.touches;decide +kernel) edge114
lemma flow100_119 : Sweep system tests HasRoutes patch100 patch119 :=
  Sweep.join flow100_109 flow110_119 (by unfold Patch.touches;decide +kernel) edge109
lemma flow080_119 : Sweep system tests HasRoutes patch080 patch119 :=
  Sweep.join flow080_099 flow100_119 (by unfold Patch.touches;decide +kernel) edge099
lemma flow120_121 : Sweep system tests HasRoutes patch120 patch121 :=
  Sweep.join cell120 cell121 (by unfold Patch.touches;decide +kernel) edge120
lemma flow120_122 : Sweep system tests HasRoutes patch120 patch122 :=
  Sweep.join flow120_121 cell122 (by unfold Patch.touches;decide +kernel) edge121
lemma flow123_124 : Sweep system tests HasRoutes patch123 patch124 :=
  Sweep.join cell123 cell124 (by unfold Patch.touches;decide +kernel) edge123
lemma flow120_124 : Sweep system tests HasRoutes patch120 patch124 :=
  Sweep.join flow120_122 flow123_124 (by unfold Patch.touches;decide +kernel) edge122
lemma flow125_126 : Sweep system tests HasRoutes patch125 patch126 :=
  Sweep.join cell125 cell126 (by unfold Patch.touches;decide +kernel) edge125
lemma flow125_127 : Sweep system tests HasRoutes patch125 patch127 :=
  Sweep.join flow125_126 cell127 (by unfold Patch.touches;decide +kernel) edge126
lemma flow128_129 : Sweep system tests HasRoutes patch128 patch129 :=
  Sweep.join cell128 cell129 (by unfold Patch.touches;decide +kernel) edge128
lemma flow125_129 : Sweep system tests HasRoutes patch125 patch129 :=
  Sweep.join flow125_127 flow128_129 (by unfold Patch.touches;decide +kernel) edge127
lemma flow120_129 : Sweep system tests HasRoutes patch120 patch129 :=
  Sweep.join flow120_124 flow125_129 (by unfold Patch.touches;decide +kernel) edge124
lemma flow130_131 : Sweep system tests HasRoutes patch130 patch131 :=
  Sweep.join cell130 cell131 (by unfold Patch.touches;decide +kernel) edge130
lemma flow130_132 : Sweep system tests HasRoutes patch130 patch132 :=
  Sweep.join flow130_131 cell132 (by unfold Patch.touches;decide +kernel) edge131
lemma flow133_134 : Sweep system tests HasRoutes patch133 patch134 :=
  Sweep.join cell133 cell134 (by unfold Patch.touches;decide +kernel) edge133
lemma flow130_134 : Sweep system tests HasRoutes patch130 patch134 :=
  Sweep.join flow130_132 flow133_134 (by unfold Patch.touches;decide +kernel) edge132
lemma flow135_136 : Sweep system tests HasRoutes patch135 patch136 :=
  Sweep.join cell135 cell136 (by unfold Patch.touches;decide +kernel) edge135
lemma flow135_137 : Sweep system tests HasRoutes patch135 patch137 :=
  Sweep.join flow135_136 cell137 (by unfold Patch.touches;decide +kernel) edge136
lemma flow138_139 : Sweep system tests HasRoutes patch138 patch139 :=
  Sweep.join cell138 cell139 (by unfold Patch.touches;decide +kernel) edge138
lemma flow135_139 : Sweep system tests HasRoutes patch135 patch139 :=
  Sweep.join flow135_137 flow138_139 (by unfold Patch.touches;decide +kernel) edge137
lemma flow130_139 : Sweep system tests HasRoutes patch130 patch139 :=
  Sweep.join flow130_134 flow135_139 (by unfold Patch.touches;decide +kernel) edge134
lemma flow120_139 : Sweep system tests HasRoutes patch120 patch139 :=
  Sweep.join flow120_129 flow130_139 (by unfold Patch.touches;decide +kernel) edge129
lemma flow140_141 : Sweep system tests HasRoutes patch140 patch141 :=
  Sweep.join cell140 cell141 (by unfold Patch.touches;decide +kernel) edge140
lemma flow140_142 : Sweep system tests HasRoutes patch140 patch142 :=
  Sweep.join flow140_141 cell142 (by unfold Patch.touches;decide +kernel) edge141
lemma flow143_144 : Sweep system tests HasRoutes patch143 patch144 :=
  Sweep.join cell143 cell144 (by unfold Patch.touches;decide +kernel) edge143
lemma flow140_144 : Sweep system tests HasRoutes patch140 patch144 :=
  Sweep.join flow140_142 flow143_144 (by unfold Patch.touches;decide +kernel) edge142
lemma flow145_146 : Sweep system tests HasRoutes patch145 patch146 :=
  Sweep.join cell145 cell146 (by unfold Patch.touches;decide +kernel) edge145
lemma flow145_147 : Sweep system tests HasRoutes patch145 patch147 :=
  Sweep.join flow145_146 cell147 (by unfold Patch.touches;decide +kernel) edge146
lemma flow148_149 : Sweep system tests HasRoutes patch148 patch149 :=
  Sweep.join cell148 cell149 (by unfold Patch.touches;decide +kernel) edge148
lemma flow145_149 : Sweep system tests HasRoutes patch145 patch149 :=
  Sweep.join flow145_147 flow148_149 (by unfold Patch.touches;decide +kernel) edge147
lemma flow140_149 : Sweep system tests HasRoutes patch140 patch149 :=
  Sweep.join flow140_144 flow145_149 (by unfold Patch.touches;decide +kernel) edge144
lemma flow150_151 : Sweep system tests HasRoutes patch150 patch151 :=
  Sweep.join cell150 cell151 (by unfold Patch.touches;decide +kernel) edge150
lemma flow150_152 : Sweep system tests HasRoutes patch150 patch152 :=
  Sweep.join flow150_151 cell152 (by unfold Patch.touches;decide +kernel) edge151
lemma flow153_154 : Sweep system tests HasRoutes patch153 patch154 :=
  Sweep.join cell153 cell154 (by unfold Patch.touches;decide +kernel) edge153
lemma flow150_154 : Sweep system tests HasRoutes patch150 patch154 :=
  Sweep.join flow150_152 flow153_154 (by unfold Patch.touches;decide +kernel) edge152
lemma flow155_156 : Sweep system tests HasRoutes patch155 patch156 :=
  Sweep.join cell155 cell156 (by unfold Patch.touches;decide +kernel) edge155
lemma flow157_158 : Sweep system tests HasRoutes patch157 patch158 :=
  Sweep.join cell157 cell158 (by unfold Patch.touches;decide +kernel) edge157
lemma flow155_158 : Sweep system tests HasRoutes patch155 patch158 :=
  Sweep.join flow155_156 flow157_158 (by unfold Patch.touches;decide +kernel) edge156
lemma flow150_158 : Sweep system tests HasRoutes patch150 patch158 :=
  Sweep.join flow150_154 flow155_158 (by unfold Patch.touches;decide +kernel) edge154
lemma flow140_158 : Sweep system tests HasRoutes patch140 patch158 :=
  Sweep.join flow140_149 flow150_158 (by unfold Patch.touches;decide +kernel) edge149
lemma flow120_158 : Sweep system tests HasRoutes patch120 patch158 :=
  Sweep.join flow120_139 flow140_158 (by unfold Patch.touches;decide +kernel) edge139
lemma flow080_158 : Sweep system tests HasRoutes patch080 patch158 :=
  Sweep.join flow080_119 flow120_158 (by unfold Patch.touches;decide +kernel) edge119
lemma flow000_158 : Sweep system tests HasRoutes patch000 patch158 :=
  Sweep.join flow000_079 flow080_158 (by unfold Patch.touches;decide +kernel) edge079
theorem routes {s : ℝ} (hs : s∈Set.Icc (6387/16384:ℝ) (16384/16384)) : HasRoutes s (path s) := by
  rw [← first,← last] at hs
  exact flow000_158.transfer part000_158 hs
end PL01.Family.TwoQuery.Slate.Alpha

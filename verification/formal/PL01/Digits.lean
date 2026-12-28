import PL01.AtanCheck
/-! Input certificates for p = 1/2. The integers were proposed by
src/lean_candidates.py and are checked entirely by Lean. -/
noncomputable section
namespace PL01.Numeric
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def zBase : ℝ := 0
def zBaseL : ℝ := 2.56539414481498575050967281096
def zBaseU : ℝ := 2.56539414481498575050967281099

lemma zBaseBounds : zBaseL ≤ root 1 zBase ∧ root 1 zBase ≤ zBaseU := by
  have hz : 0 ≤ zBase := by norm_num [zBase]
  constructor
  · apply le_of_lt (lt_root_of_F zero_lt_one hz ?_)
    refine neg hz (by norm_num [zBase,zBaseL])
      20946355479734435304040877781066097546490679742604713255928814178886939 9761145601379669007327465206444024757976224478693723
      51307882896299715010193456219200000000000000000000000000000000000000000 11954913014196317864559631392572580535556178678704564
      (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
    all_goals norm_num [zBaseL,zBase,val,scale,kl,ku]
  · apply le_of_lt (root_lt_of_F zero_lt_one hz (by norm_num [zBaseU]) ?_)
    refine pos hz (by norm_num [zBase,zBaseU])
      20946355479734435304040877781311046520768997552422731400636193327583193 9761145601379669007327465206483460385597738195545823
      51307882896299715010193456219800000000000000000000000000000000000000000 11954913014196317864559631392591625998038521260960364
      (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
    all_goals norm_num [zBaseU,zBase,val,scale,kl,ku]

def zBestLo : ℝ := 0.1838502069368813174444187
def zBestLoL : ℝ := 2.62768021180682527867937691498
def zBestLoU : ℝ := 2.62768021180682527867937691501

lemma zBestLoBounds : zBestLoL ≤ root 1 zBestLo ∧ root 1 zBestLo ≤ zBestLoU := by
  have hz : 0 ≤ zBestLo := by norm_num [zBestLo]
  constructor
  · apply le_of_lt (lt_root_of_F zero_lt_one hz ?_)
    refine neg hz (by norm_num [zBestLo,zBestLoL])
      15092879547846460455107369160437220670623553352393711480545364097444934 8549058590317712406125600189461646488041373621364791
      26276802118068252786793780521635167385100450057437361624021641640915404 10470415663717826253926487979621290463966739214123687
      (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
    all_goals norm_num [zBestLoL,zBestLo,val,scale,kl,ku]
  · apply le_of_lt (root_lt_of_F zero_lt_one hz (by norm_num [zBestLoU]) ?_)
    refine pos hz (by norm_num [zBestLo,zBestLoU])
      15092879547846460455107369160580520884912923140322047301154385654668418 8549058590317712406125600189499564430039707584149716
      26276802118068252786793780521790237519889060169931936080150502462284514 10470415663717826253926487979638305890933688650981799
      (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
    all_goals norm_num [zBestLoU,zBestLo,val,scale,kl,ku]

def zBestHi : ℝ := 0.1838502069368813174444190
def zBestHiL : ℝ := 2.62768021180682527867937703000
def zBestHiU : ℝ := 2.62768021180682527867937703003

lemma zBestHiBounds : zBestHiL ≤ root 1 zBestHi ∧ root 1 zBestHi ≤ zBestHiU := by
  have hz : 0 ≤ zBestHi := by norm_num [zBestHi]
  constructor
  · apply le_of_lt (lt_root_of_F zero_lt_one hz ?_)
    refine neg hz (by norm_num [zBestHi,zBestHiL])
      15092879547846460455107361857489584537315080897964107593437037903507510 8549058590317712406125598257065758198607807267984925
      26276802118068252786793758952765525487246270232323029116409853185182284 10470415663717826253926485612927493159534607091288125
      (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
    all_goals norm_num [zBestHiL,zBestHi,val,scale,kl,ku]
  · apply le_of_lt (root_lt_of_F zero_lt_one hz (by norm_num [zBestHiU]) ?_)
    refine pos hz (by norm_num [zBestHi,zBestHiU])
      15092879547846460455107361857632884751604450685892443307369168231036545 8549058590317712406125598257103676140606141230769849
      26276802118068252786793758952920595622034880344817603320936226080455789 10470415663717826253926485612944508586501556528146237
      (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
    all_goals norm_num [zBestHiU,zBestHi,val,scale,kl,ku]

def zTestLo : ℝ := 0.2157525093374146917774956
def zTestLoL : ℝ := 2.64033810406184874603996947773
def zTestLoU : ℝ := 2.64033810406184874603996947776

lemma zTestLoBounds : zTestLoL ≤ root 1 zTestLo ∧ root 1 zTestLo ≤ zTestLoU := by
  have hz : 0 ≤ zTestLo := by norm_num [zTestLo]
  constructor
  · apply le_of_lt (lt_root_of_F zero_lt_one hz ?_)
    refine neg hz (by norm_num [zTestLo,zTestLoL])
      14347764305544615820237536550687325786797291100775309150714232669317487 8344930645264751290505287346363963867785485566989603
      24158254349830412836411237941681828854237037311159716214918113855518992 10220411009906508036310322947347256034495373056949883
      (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
    all_goals norm_num [zTestLoL,zTestLo,val,scale,kl,ku]
  · apply le_of_lt (root_lt_of_F zero_lt_one hz (by norm_num [zTestLoU]) ?_)
    refine pos hz (by norm_num [zTestLo,zTestLoU])
      14347764305544615820237536550819983582618253400852644353863118620144588 8344930645264751290505287346401583340946657209554971
      24158254349830412836411237941813249288725837331156584693425195963151888 10220411009906508036310322947363930334179099010239962
      (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
    all_goals norm_num [zTestLoU,zTestLo,val,scale,kl,ku]

def zTestHi : ℝ := 0.2157525093374146917774959
def zTestHiL : ℝ := 2.64033810406184874603996960099
def zTestHiU : ℝ := 2.64033810406184874603996960102

lemma zTestHiBounds : zTestHiL ≤ root 1 zTestHi ∧ root 1 zTestHi ≤ zTestHiU := by
  have hz : 0 ≤ zTestHi := by norm_num [zTestHi]
  constructor
  · apply le_of_lt (lt_root_of_F zero_lt_one hz ?_)
    refine neg hz (by norm_num [zTestHi,zTestHiL])
      14347764305544615820237529829263956102340707989685695279138498141763648 8344930645264751290505285440283703029014249039642081
      24158254349830412836411219542306698364497015922300840153352050489255768 10220411009906508036310320612880046939807524916389538
      (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
    all_goals norm_num [zTestHiL,zTestHi,val,scale,kl,ku]
  · apply le_of_lt (root_lt_of_F zero_lt_one hz (by norm_num [zTestHiU]) ?_)
    refine pos hz (by norm_num [zTestHi,zTestHiU])
      14347764305544615820237529829396613898161670289763030388440430625559787 8344930645264751290505285440321322502175420682207448
      24158254349830412836411219542438118798985815942297708435660212399697156 10220411009906508036310320612896721239491250869679617
      (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
    all_goals norm_num [zTestHiU,zTestHi,val,scale,kl,ku]

end PL01.Numeric

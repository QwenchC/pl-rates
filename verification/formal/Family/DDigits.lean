import Family.DNumber
/-! Directed checks for three exponents. Generated lemmas from src/radial_digits.py. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Radial
open Interp Interp.PairTest intervalIntegral
variable {p t u r c T S a : ℝ} {g w x y z : E}
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

theorem no_cap {c : ℝ} (hc : Critical (0) c) :
    1.83438301988793190307 < extent (0) c/c ∧
    extent (0) c/c < 1.83438301988793190308 := by
  apply digit_bound (l:=1.6336358345040867173754676713) (h:=1.6336358345040867173754676716)
    (by norm_num) (by norm_num) hc (by norm_num) (by norm_num)
  · apply lo _ _ 16336358345040867173754676713000000000000000000000000000000000000000000 8860137504240071852808783999029964609221393604723891 (by decide +kernel)
    all_goals norm_num [PL01.Numeric.val,PL01.Numeric.scale]
  · apply hi _ _ 16336358345040867173754676716000000000000000000000000000000000000000000 8860137504240071852808783999739218125459289228403980 (by decide +kernel)
    all_goals norm_num [PL01.Numeric.val,PL01.Numeric.scale]
  all_goals norm_num

theorem half_cap {c : ℝ} (hc : Critical (0.5) c) :
    1.10317718133659105311 < extent (0.5) c/c ∧
    extent (0.5) c/c < 1.10317718133659105312 := by
  apply digit_bound (l:=0.6862236577448988466314080328) (h:=0.6862236577448988466314080331)
    (by norm_num) (by norm_num) hc (by norm_num) (by norm_num)
  · apply lo _ _ 6862236577448988466314080328000000000000000000000000000000000000000000 5216488141428583218265236834996196578565956428278469 (by decide +kernel)
    all_goals norm_num [PL01.Numeric.val,PL01.Numeric.scale]
  · apply hi _ _ 6862236577448988466314080331000000000000000000000000000000000000000000 5216488141428583218265236836765235988998128105929971 (by decide +kernel)
    all_goals norm_num [PL01.Numeric.val,PL01.Numeric.scale]
  all_goals norm_num

theorem near_unit {c : ℝ} (hc : Critical (0.9) c) :
    1.00272532349213838464 < extent (0.9) c/c ∧
    extent (0.9) c/c < 1.00272532349213838465 := by
  apply digit_bound (l:=0.2355851024959778836917773675) (h:=0.2355851024959778836917773678)
    (by norm_num) (by norm_num) hc (by norm_num) (by norm_num)
  · apply lo _ _ 2355851024959778836917773675000000000000000000000000000000000000000000 2006783362510905912103707460243611050648597358394984 (by decide +kernel)
    all_goals norm_num [PL01.Numeric.val,PL01.Numeric.scale]
  · apply hi _ _ 2355851024959778836917773678000000000000000000000000000000000000000000 2006783362510905912103707462708873366611570097285662 (by decide +kernel)
    all_goals norm_num [PL01.Numeric.val,PL01.Numeric.scale]
  all_goals norm_num

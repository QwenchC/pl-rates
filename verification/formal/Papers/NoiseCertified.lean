import Papers.NoiseCellObsI
import Papers.NoiseCellWallI
import Papers.NoiseCellPreI
import Papers.NoiseCellPostI
import Papers.NoiseCellObsR
import Papers.NoiseCellWallR
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise

open Curve

theorem threshold_improved : 164276/10000 ≤ threshold ∧ threshold < 1643057/100000 := by
  have F := safe goodI spos (by norm_num [valI] : 0≤valI) unit.le safeI StageObsI.result endI
  exact ⟨initial_of_curve F (fun _ hw _ hv =>
    wall_ok goodI StageWallI.result StagePreI.result StagePostI.result hw hv),narrow.2⟩

theorem slope_improved : 290253/10000 < slope ∧ slope ≤ 2906/100 := by
  have h : uR^2+xR^2≤1 := by
    rw [uR,sq_sqrt (by norm_num [xR])]
    linarith
  have F := safe goodR one_pos zero_le_one h safeR.1 StageObsR.result endR
  refine ⟨safeR.2.trans_le (ray F (h:=feeR) (by norm_num [feeR]) ?_),slope_hi⟩
  intro w hw
  rw [wall_far]
  exact StageWallR.result w hw

theorem comparison_bounds : 954/1000 < 2*m/slope ∧ 2*m/slope < 956/1000 := by
  rw [lt_div_iff₀ slope_pos,div_lt_iff₀ slope_pos]
  constructor <;> linarith only [slope_improved.1,slope_improved.2,constants.2.2.1.1,constants.2.2.1.2]

end PL01.Family.Coin.Noise

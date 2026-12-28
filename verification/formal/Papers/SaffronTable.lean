import Papers.SaffronValue
import Papers.SaffronRow6
import Papers.SaffronRow9
import Papers.SaffronRow12
import Papers.SaffronRow15
import Papers.SaffronRow21
import Papers.SaffronRow30
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield.Check
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Seeds
variable {q : Data} {ε ξ ω p c x y : ℝ}

open Seeds.Interval.Table
theorem lower_table :
    31.0100791577 < Seeds.Interval.Table.scale 0.000001 (full 0.000001) ∧
    34.9106674581 < Seeds.Interval.Table.scale 0.000000001 (full 0.000000001) ∧
    35.2798132478 < Seeds.Interval.Table.scale 0.000000000001 (full 0.000000000001) ∧
    35.3165240465 < Seeds.Interval.Table.scale 0.000000000000001 (full 0.000000000000001) ∧
    35.3205599774 < Seeds.Interval.Table.scale 0.000000000000000000001 (full 0.000000000000000000001) ∧
    35.3206007014 < Seeds.Interval.Table.scale 0.000000000000000000000000000001 (full 0.000000000000000000000000000001) :=
  ⟨input6.value,input9.value,input12.value,input15.value,input21.value,input30.value⟩

end PL01.Family.Coin.Trails.Arc.Shield.Check

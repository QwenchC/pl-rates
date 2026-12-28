import Papers.OrchidIdentity
import Papers.OrchidStar
import Papers.OrchidExample
import Papers.OrchidRow6
import Papers.OrchidRow9
import Papers.OrchidRow12
import Papers.OrchidRow15
import Papers.OrchidRow21
import Papers.OrchidRow30
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval.Table
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Trails
open Trails.Arc.Shield
variable {p x y : ℝ} {n : ℕ}

theorem upper_table :
    Upper 0.000001 42 218.6066413642 219.2834002171 ∧
    Upper 0.000000001 419 48.7202227753 48.7880600653 ∧
    Upper 0.000000000001 4184 36.6194388524 36.6262323095 ∧
    Upper 0.000000000000001 41836 35.4500800281 35.4507594387 ∧
    Upper 0.000000000000000000001 4183597 35.3218950909 35.3219018850 ∧
    Upper 0.000000000000000000000000000001 4183596348 35.3206020366 35.3206020434 :=
  ⟨row6.report,row9.report,row12.report,row15.report,row21.report,row30.report⟩

end PL01.Family.Coin.Seeds.Interval.Table

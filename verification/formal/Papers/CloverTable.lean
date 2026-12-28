import Papers.CloverLine0
import Papers.CloverLine1
import Papers.CloverLine2
import Papers.CloverLine3
import Papers.CloverLine4
import Papers.CloverLine5
import Papers.CloverLine6
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Decimals
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

/-- All seven rows in Paper III, Table 1. The integers in the three policy columns
    are scaled by 10⁶, and those of the exact objective by 10¹⁰. -/
theorem table :
    Printed (numbers (1/1000)) 2265438 2471016 867788 9891725556 ∧
    Printed (numbers (1/20)) 1820879 2376665 340860 6538856680 ∧
    Printed (numbers (1/10)) 1816718 2004950 185015 4578413272 ∧
    Printed (numbers (1/4)) 1658374 1637413 45527 1664936041 ∧
    Printed (numbers (1/2)) 1370117 1360508 5160 261083707 ∧
    Printed (numbers (3/4)) 1154880 1154204 173 15044840 ∧
    Printed (numbers (9/10)) 1054891 1054874 2 380811 :=
  ⟨Line0.table_row,Line1.table_row,Line2.table_row,Line3.table_row,
    Line4.table_row,Line5.table_row,Line6.table_row⟩

end PL01.Family.TwoQuery.Slate.Decimals

import Papers.TileBitsXM
import Papers.TileProps
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
variable {x y z h r : ℝ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

lemma testXMcoef (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ 315-shape ((-r)*(quota (-r) (0)+(1-quota (-r) (0))*x))-1 := by
  apply Polys.closed Calc.XMcoef_ok (F:=fun x r z => 315-shape ((-r)*(quota (-r) (0)+(1-quota (-r) (0))*x))-1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.XMcoef,val_shape,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testXMbound (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ obstruct (quota (-r) (0)+(1-quota (-r) (0))*x) (-r) := by
  apply Polys.closed Calc.XMbound_ok (F:=fun x r z => obstruct (quota (-r) (0)+(1-quota (-r) (0))*x) (-r)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.XMbound,val_obstruct,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma boxXM (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    Gate (quota (-r) (0)+(1-quota (-r) (0))*x) (-r) :=
  ⟨testXMcoef hx hr hz,
    testXMbound hx hr hz⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Tile

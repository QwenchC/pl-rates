import Papers.TileBitsXP
import Papers.TileProps
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
variable {x y z h r : ℝ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

lemma testXPcoef (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ 315-shape ((3/4*r)*(quota (3/4*r) ((3/4*r))+(1-quota (3/4*r) ((3/4*r)))*x))-1 := by
  apply Polys.closed Calc.XPcoef_ok (F:=fun x r z => 315-shape ((3/4*r)*(quota (3/4*r) ((3/4*r))+(1-quota (3/4*r) ((3/4*r)))*x))-1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.XPcoef,val_shape,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testXPbound (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ obstruct (quota (3/4*r) ((3/4*r))+(1-quota (3/4*r) ((3/4*r)))*x) (3/4*r) := by
  apply Polys.closed Calc.XPbound_ok (F:=fun x r z => obstruct (quota (3/4*r) ((3/4*r))+(1-quota (3/4*r) ((3/4*r)))*x) (3/4*r)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.XPbound,val_obstruct,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma boxXP (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    Gate (quota (3/4*r) ((3/4*r))+(1-quota (3/4*r) ((3/4*r)))*x) (3/4*r) :=
  ⟨testXPcoef hx hr hz,
    testXPbound hx hr hz⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Tile

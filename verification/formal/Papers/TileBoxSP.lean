import Papers.TileBitsSP
import Papers.TileProps
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
variable {x y z h r : ℝ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

lemma testSPlength (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ 1-bias (2/5*x) (3/4*r) ((3/4*r)) := by
  apply Polys.closed Calc.SPlength_ok (F:=fun x r z => 1-bias (2/5*x) (3/4*r) ((3/4*r))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SPlength,val_bias,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSPomega (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ omega (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) := by
  apply Polys.closed Calc.SPomega_ok (F:=fun x r z => omega (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SPomega,val_omega,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSPdisc (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ disc (2/5*x) (3/4*r) (bias (2/5*x) (3/4*r) ((3/4*r))) (-(z)) (rear (2/5*x) (-(z)) (1/3)) 1 := by
  apply Polys.closed Calc.SPdisc_ok (F:=fun x r z => disc (2/5*x) (3/4*r) (bias (2/5*x) (3/4*r) ((3/4*r))) (-(z)) (rear (2/5*x) (-(z)) (1/3)) 1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SPdisc,val_disc,val_rear,val_bias,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSPHA0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkA (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x) := by
  apply Polys.closed Calc.SPHA0_ok (F:=fun x r z => darkA (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SPHA0,val_darkA,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSPEA0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ short (2/5*x) (3/4*r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkA (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x)) := by
  apply Polys.closed Calc.SPEA0_ok (F:=fun x r z => short (2/5*x) (3/4*r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkA (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SPEA0,val_short,val_darkA,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSPHB0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkA (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1 := by
  apply Polys.closed Calc.SPHB0_ok (F:=fun x r z => darkA (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SPHB0,val_darkA,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSPEB0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ long (2/5*x) (3/4*r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkA (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1) := by
  apply Polys.closed Calc.SPEB0_ok (F:=fun x r z => long (2/5*x) (3/4*r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkA (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SPEB0,val_long,val_darkA,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSPHA1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkB (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x) := by
  apply Polys.closed Calc.SPHA1_ok (F:=fun x r z => darkB (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SPHA1,val_darkB,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSPEA1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ short (2/5*x) (3/4*r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkB (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x)) := by
  apply Polys.closed Calc.SPEA1_ok (F:=fun x r z => short (2/5*x) (3/4*r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkB (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SPEA1,val_short,val_darkB,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSPHB1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkB (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1 := by
  apply Polys.closed Calc.SPHB1_ok (F:=fun x r z => darkB (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SPHB1,val_darkB,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSPEB1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ long (2/5*x) (3/4*r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkB (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1) := by
  apply Polys.closed Calc.SPEB1_ok (F:=fun x r z => long (2/5*x) (3/4*r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkB (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SPEB1,val_long,val_darkB,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma boxSP (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    Shade (2/5*x) (3/4*r) ((3/4*r)) (-(z)) (1/3) :=
  ⟨testSPlength hx hr hz,
    testSPomega hx hr hz,
    testSPdisc hx hr hz,
    testSPHA0 hx hr hz,
    testSPEA0 hx hr hz,
    testSPHB0 hx hr hz,
    testSPEB0 hx hr hz,
    testSPHA1 hx hr hz,
    testSPEA1 hx hr hz,
    testSPHB1 hx hr hz,
    testSPEB1 hx hr hz⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Tile

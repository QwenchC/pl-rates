import Papers.TileBitsFM
import Papers.TileProps
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
variable {x y z h r : ℝ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

lemma testFMlength (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ 1-bias (quota (-r) (0)*x) (-r) (0) := by
  apply Polys.closed Calc.FMlength_ok (F:=fun x r z => 1-bias (quota (-r) (0)*x) (-r) (0)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.FMlength,val_bias,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testFMomega (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ omega (quota (-r) (0)*x) (-r) (0) (z) (front (quota (-r) (0)*x) (z)) (1/2*(quota (-r) (0)*x))-1/1000 := by
  apply Polys.closed Calc.FMomega_ok (F:=fun x r z => omega (quota (-r) (0)*x) (-r) (0) (z) (front (quota (-r) (0)*x) (z)) (1/2*(quota (-r) (0)*x))-1/1000) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.FMomega,val_omega,val_front,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testFMdisc (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ disc (quota (-r) (0)*x) (-r) (bias (quota (-r) (0)*x) (-r) (0)) (z) (front (quota (-r) (0)*x) (z)) (3/5) := by
  apply Polys.closed Calc.FMdisc_ok (F:=fun x r z => disc (quota (-r) (0)*x) (-r) (bias (quota (-r) (0)*x) (-r) (0)) (z) (front (quota (-r) (0)*x) (z)) (3/5)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.FMdisc,val_disc,val_front,val_bias,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testFMHA0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ bright (quota (-r) (0)*x) (-r) (0) (z) (front (quota (-r) (0)*x) (z)) (quota (-r) (0)*x) := by
  apply Polys.closed Calc.FMHA0_ok (F:=fun x r z => bright (quota (-r) (0)*x) (-r) (0) (z) (front (quota (-r) (0)*x) (z)) (quota (-r) (0)*x)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.FMHA0,val_bright,val_front,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testFMEA0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ short (quota (-r) (0)*x) (-r) (z) (front (quota (-r) (0)*x) (z)) (bright (quota (-r) (0)*x) (-r) (0) (z) (front (quota (-r) (0)*x) (z)) (quota (-r) (0)*x)) := by
  apply Polys.closed Calc.FMEA0_ok (F:=fun x r z => short (quota (-r) (0)*x) (-r) (z) (front (quota (-r) (0)*x) (z)) (bright (quota (-r) (0)*x) (-r) (0) (z) (front (quota (-r) (0)*x) (z)) (quota (-r) (0)*x))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.FMEA0,val_short,val_bright,val_front,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testFMHB0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ bright (quota (-r) (0)*x) (-r) (0) (z) (front (quota (-r) (0)*x) (z)) 1 := by
  apply Polys.closed Calc.FMHB0_ok (F:=fun x r z => bright (quota (-r) (0)*x) (-r) (0) (z) (front (quota (-r) (0)*x) (z)) 1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.FMHB0,val_bright,val_front,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testFMEB0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ long (quota (-r) (0)*x) (-r) (z) (front (quota (-r) (0)*x) (z)) (bright (quota (-r) (0)*x) (-r) (0) (z) (front (quota (-r) (0)*x) (z)) 1) := by
  apply Polys.closed Calc.FMEB0_ok (F:=fun x r z => long (quota (-r) (0)*x) (-r) (z) (front (quota (-r) (0)*x) (z)) (bright (quota (-r) (0)*x) (-r) (0) (z) (front (quota (-r) (0)*x) (z)) 1)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.FMEB0,val_long,val_bright,val_front,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma boxFM (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    Sun (quota (-r) (0)*x) (-r) (0) (z) :=
  ⟨testFMlength hx hr hz,
    testFMomega hx hr hz,
    testFMdisc hx hr hz,
    testFMHA0 hx hr hz,
    testFMEA0 hx hr hz,
    testFMHB0 hx hr hz,
    testFMEB0 hx hr hz⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Tile

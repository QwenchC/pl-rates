import Papers.TileBitsFP
import Papers.TileProps
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
variable {x y z h r : ℝ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

lemma testFPlength (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ 1-bias (quota (3/4*r) ((3/4*r))*x) (3/4*r) ((3/4*r)) := by
  apply Polys.closed Calc.FPlength_ok (F:=fun x r z => 1-bias (quota (3/4*r) ((3/4*r))*x) (3/4*r) ((3/4*r))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.FPlength,val_bias,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testFPomega (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ omega (quota (3/4*r) ((3/4*r))*x) (3/4*r) ((3/4*r)) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) (1/2*(quota (3/4*r) ((3/4*r))*x))-1/1000 := by
  apply Polys.closed Calc.FPomega_ok (F:=fun x r z => omega (quota (3/4*r) ((3/4*r))*x) (3/4*r) ((3/4*r)) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) (1/2*(quota (3/4*r) ((3/4*r))*x))-1/1000) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.FPomega,val_omega,val_front,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testFPdisc (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ disc (quota (3/4*r) ((3/4*r))*x) (3/4*r) (bias (quota (3/4*r) ((3/4*r))*x) (3/4*r) ((3/4*r))) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) (3/5) := by
  apply Polys.closed Calc.FPdisc_ok (F:=fun x r z => disc (quota (3/4*r) ((3/4*r))*x) (3/4*r) (bias (quota (3/4*r) ((3/4*r))*x) (3/4*r) ((3/4*r))) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) (3/5)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.FPdisc,val_disc,val_front,val_bias,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testFPHA0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ bright (quota (3/4*r) ((3/4*r))*x) (3/4*r) ((3/4*r)) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) (quota (3/4*r) ((3/4*r))*x) := by
  apply Polys.closed Calc.FPHA0_ok (F:=fun x r z => bright (quota (3/4*r) ((3/4*r))*x) (3/4*r) ((3/4*r)) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) (quota (3/4*r) ((3/4*r))*x)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.FPHA0,val_bright,val_front,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testFPEA0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ short (quota (3/4*r) ((3/4*r))*x) (3/4*r) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) (bright (quota (3/4*r) ((3/4*r))*x) (3/4*r) ((3/4*r)) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) (quota (3/4*r) ((3/4*r))*x)) := by
  apply Polys.closed Calc.FPEA0_ok (F:=fun x r z => short (quota (3/4*r) ((3/4*r))*x) (3/4*r) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) (bright (quota (3/4*r) ((3/4*r))*x) (3/4*r) ((3/4*r)) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) (quota (3/4*r) ((3/4*r))*x))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.FPEA0,val_short,val_bright,val_front,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testFPHB0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ bright (quota (3/4*r) ((3/4*r))*x) (3/4*r) ((3/4*r)) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) 1 := by
  apply Polys.closed Calc.FPHB0_ok (F:=fun x r z => bright (quota (3/4*r) ((3/4*r))*x) (3/4*r) ((3/4*r)) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) 1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.FPHB0,val_bright,val_front,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testFPEB0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ long (quota (3/4*r) ((3/4*r))*x) (3/4*r) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) (bright (quota (3/4*r) ((3/4*r))*x) (3/4*r) ((3/4*r)) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) 1) := by
  apply Polys.closed Calc.FPEB0_ok (F:=fun x r z => long (quota (3/4*r) ((3/4*r))*x) (3/4*r) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) (bright (quota (3/4*r) ((3/4*r))*x) (3/4*r) ((3/4*r)) (z) (front (quota (3/4*r) ((3/4*r))*x) (z)) 1)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.FPEB0,val_long,val_bright,val_front,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma boxFP (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    Sun (quota (3/4*r) ((3/4*r))*x) (3/4*r) ((3/4*r)) (z) :=
  ⟨testFPlength hx hr hz,
    testFPomega hx hr hz,
    testFPdisc hx hr hz,
    testFPHA0 hx hr hz,
    testFPEA0 hx hr hz,
    testFPHB0 hx hr hz,
    testFPEB0 hx hr hz⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Tile

import Papers.TileBitsSM
import Papers.TileProps
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
variable {x y z h r : ℝ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

lemma testSMlength (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ 1-bias (2/5*x) (-r) (0) := by
  apply Polys.closed Calc.SMlength_ok (F:=fun x r z => 1-bias (2/5*x) (-r) (0)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SMlength,val_bias,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSMomegal (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ omega (2/5*x) (-r) (0) (-(1/2*z)) (rear (2/5*x) (-(1/2*z)) (1/3)) (speed (2/5*x) (-(1/2*z)) (1/3)) := by
  apply Polys.closed Calc.SMomegal_ok (F:=fun x r z => omega (2/5*x) (-r) (0) (-(1/2*z)) (rear (2/5*x) (-(1/2*z)) (1/3)) (speed (2/5*x) (-(1/2*z)) (1/3))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SMomegal,val_omega,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSMomegar (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ omega (2/5*x) (-r) (0) (-(1/2+1/2*z)) (rear (2/5*x) (-(1/2+1/2*z)) (1/3)) (speed (2/5*x) (-(1/2+1/2*z)) (1/3)) := by
  apply Polys.closed Calc.SMomegar_ok (F:=fun x r z => omega (2/5*x) (-r) (0) (-(1/2+1/2*z)) (rear (2/5*x) (-(1/2+1/2*z)) (1/3)) (speed (2/5*x) (-(1/2+1/2*z)) (1/3))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SMomegar,val_omega,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSMomega (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ omega (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) := by
  exact span (f:=fun z => omega (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3))) (h:=1/2) (r:=1/2) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testSMomegal hx hr hz) (fun _ hz => testSMomegar hx hr hz) hz

lemma testSMdisc (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ disc (2/5*x) (-r) (bias (2/5*x) (-r) (0)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) 1 := by
  apply Polys.closed Calc.SMdisc_ok (F:=fun x r z => disc (2/5*x) (-r) (bias (2/5*x) (-r) (0)) (-(z)) (rear (2/5*x) (-(z)) (1/3)) 1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SMdisc,val_disc,val_rear,val_bias,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSMHA0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkA (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x) := by
  apply Polys.closed Calc.SMHA0_ok (F:=fun x r z => darkA (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SMHA0,val_darkA,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSMEA0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ short (2/5*x) (-r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkA (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x)) := by
  apply Polys.closed Calc.SMEA0_ok (F:=fun x r z => short (2/5*x) (-r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkA (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SMEA0,val_short,val_darkA,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSMHB0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkA (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1 := by
  apply Polys.closed Calc.SMHB0_ok (F:=fun x r z => darkA (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SMHB0,val_darkA,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSMEB0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ long (2/5*x) (-r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkA (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1) := by
  apply Polys.closed Calc.SMEB0_ok (F:=fun x r z => long (2/5*x) (-r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkA (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SMEB0,val_long,val_darkA,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSMHA1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkB (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x) := by
  apply Polys.closed Calc.SMHA1_ok (F:=fun x r z => darkB (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SMHA1,val_darkB,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSMEA1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ short (2/5*x) (-r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkB (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x)) := by
  apply Polys.closed Calc.SMEA1_ok (F:=fun x r z => short (2/5*x) (-r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkB (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) (2/5*x))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SMEA1,val_short,val_darkB,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSMHB1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkB (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1 := by
  apply Polys.closed Calc.SMHB1_ok (F:=fun x r z => darkB (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SMHB1,val_darkB,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testSMEB1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ long (2/5*x) (-r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkB (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1) := by
  apply Polys.closed Calc.SMEB1_ok (F:=fun x r z => long (2/5*x) (-r) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (darkB (2/5*x) (-r) (0) (-(z)) (rear (2/5*x) (-(z)) (1/3)) (speed (2/5*x) (-(z)) (1/3)) 1)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.SMEB1,val_long,val_darkB,val_speed,val_rear,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma boxSM (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    Shade (2/5*x) (-r) (0) (-(z)) (1/3) :=
  ⟨testSMlength hx hr hz,
    testSMomega hx hr hz,
    testSMdisc hx hr hz,
    testSMHA0 hx hr hz,
    testSMEA0 hx hr hz,
    testSMHB0 hx hr hz,
    testSMEB0 hx hr hz,
    testSMHA1 hx hr hz,
    testSMEA1 hx hr hz,
    testSMHB1 hx hr hz,
    testSMEB1 hx hr hz⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Tile

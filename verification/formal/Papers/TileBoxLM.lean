import Papers.TileBitsLM
import Papers.TileProps
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
variable {x y z h r : ℝ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

lemma testLMlength (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ 1-bias (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) := by
  apply Polys.closed Calc.LMlength_ok (F:=fun x r z => 1-bias (2/5+(quota (-r) (0)-2/5)*x) (-r) (0)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LMlength,val_bias,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLMomegal (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ omega (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(12/25*z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(12/25*z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(12/25*z)) (7/8)) := by
  apply Polys.closed Calc.LMomegal_ok (F:=fun x r z => omega (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(12/25*z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(12/25*z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(12/25*z)) (7/8))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LMomegal,val_omega,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLMomegar (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ omega (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(12/25+13/25*z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(12/25+13/25*z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(12/25+13/25*z)) (7/8)) := by
  apply Polys.closed Calc.LMomegar_ok (F:=fun x r z => omega (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(12/25+13/25*z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(12/25+13/25*z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(12/25+13/25*z)) (7/8))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LMomegar,val_omega,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLMomega (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ omega (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) := by
  exact span (f:=fun z => omega (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8))) (h:=12/25) (r:=13/25) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testLMomegal hx hr hz) (fun _ hz => testLMomegar hx hr hz) hz

lemma testLMdisc (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ disc (2/5+(quota (-r) (0)-2/5)*x) (-r) (bias (2/5+(quota (-r) (0)-2/5)*x) (-r) (0)) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) 1 := by
  apply Polys.closed Calc.LMdisc_ok (F:=fun x r z => disc (2/5+(quota (-r) (0)-2/5)*x) (-r) (bias (2/5+(quota (-r) (0)-2/5)*x) (-r) (0)) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) 1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LMdisc,val_disc,val_rear,val_bias,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLMHA0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkA (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (2/5+(quota (-r) (0)-2/5)*x) := by
  apply Polys.closed Calc.LMHA0_ok (F:=fun x r z => darkA (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (2/5+(quota (-r) (0)-2/5)*x)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LMHA0,val_darkA,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLMEA0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ short (2/5+(quota (-r) (0)-2/5)*x) (-r) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (darkA (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (2/5+(quota (-r) (0)-2/5)*x)) := by
  apply Polys.closed Calc.LMEA0_ok (F:=fun x r z => short (2/5+(quota (-r) (0)-2/5)*x) (-r) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (darkA (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (2/5+(quota (-r) (0)-2/5)*x))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LMEA0,val_short,val_darkA,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLMHB0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkA (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) 1 := by
  apply Polys.closed Calc.LMHB0_ok (F:=fun x r z => darkA (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) 1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LMHB0,val_darkA,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLMEB0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ long (2/5+(quota (-r) (0)-2/5)*x) (-r) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (darkA (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) 1) := by
  apply Polys.closed Calc.LMEB0_ok (F:=fun x r z => long (2/5+(quota (-r) (0)-2/5)*x) (-r) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (darkA (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) 1)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LMEB0,val_long,val_darkA,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLMHA1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkB (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (2/5+(quota (-r) (0)-2/5)*x) := by
  apply Polys.closed Calc.LMHA1_ok (F:=fun x r z => darkB (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (2/5+(quota (-r) (0)-2/5)*x)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LMHA1,val_darkB,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLMEA1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ short (2/5+(quota (-r) (0)-2/5)*x) (-r) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (darkB (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (2/5+(quota (-r) (0)-2/5)*x)) := by
  apply Polys.closed Calc.LMEA1_ok (F:=fun x r z => short (2/5+(quota (-r) (0)-2/5)*x) (-r) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (darkB (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (2/5+(quota (-r) (0)-2/5)*x))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LMEA1,val_short,val_darkB,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLMHB1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkB (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) 1 := by
  apply Polys.closed Calc.LMHB1_ok (F:=fun x r z => darkB (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) 1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LMHB1,val_darkB,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLMEB1l (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ long (2/5+(quota (-r) (0)-2/5)*x) (-r) (-(3/4*z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(3/4*z)) (7/8)) (darkB (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(3/4*z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(3/4*z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(3/4*z)) (7/8)) 1) := by
  apply Polys.closed Calc.LMEB1l_ok (F:=fun x r z => long (2/5+(quota (-r) (0)-2/5)*x) (-r) (-(3/4*z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(3/4*z)) (7/8)) (darkB (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(3/4*z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(3/4*z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(3/4*z)) (7/8)) 1)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LMEB1l,val_long,val_darkB,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLMEB1r (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ long (2/5+(quota (-r) (0)-2/5)*x) (-r) (-(3/4+1/4*z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(3/4+1/4*z)) (7/8)) (darkB (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(3/4+1/4*z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(3/4+1/4*z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(3/4+1/4*z)) (7/8)) 1) := by
  apply Polys.closed Calc.LMEB1r_ok (F:=fun x r z => long (2/5+(quota (-r) (0)-2/5)*x) (-r) (-(3/4+1/4*z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(3/4+1/4*z)) (7/8)) (darkB (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(3/4+1/4*z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(3/4+1/4*z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(3/4+1/4*z)) (7/8)) 1)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LMEB1r,val_long,val_darkB,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLMEB1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ long (2/5+(quota (-r) (0)-2/5)*x) (-r) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (darkB (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) 1) := by
  exact span (f:=fun z => long (2/5+(quota (-r) (0)-2/5)*x) (-r) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (darkB (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (rear (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (-r) (0)-2/5)*x) (-(z)) (7/8)) 1)) (h:=3/4) (r:=1/4) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testLMEB1l hx hr hz) (fun _ hz => testLMEB1r hx hr hz) hz

lemma boxLM (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    Shade (2/5+(quota (-r) (0)-2/5)*x) (-r) (0) (-(z)) (7/8) :=
  ⟨testLMlength hx hr hz,
    testLMomega hx hr hz,
    testLMdisc hx hr hz,
    testLMHA0 hx hr hz,
    testLMEA0 hx hr hz,
    testLMHB0 hx hr hz,
    testLMEB0 hx hr hz,
    testLMHA1 hx hr hz,
    testLMEA1 hx hr hz,
    testLMHB1 hx hr hz,
    testLMEB1 hx hr hz⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Tile

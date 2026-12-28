import Papers.TileBitsLP
import Papers.TileProps
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
variable {x y z h r : ℝ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

lemma testLPlength (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ 1-bias (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) := by
  apply Polys.closed Calc.LPlength_ok (F:=fun x r z => 1-bias (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LPlength,val_bias,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLPomegal (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ omega (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(12/25*z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(12/25*z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(12/25*z)) (7/8)) := by
  apply Polys.closed Calc.LPomegal_ok (F:=fun x r z => omega (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(12/25*z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(12/25*z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(12/25*z)) (7/8))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LPomegal,val_omega,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLPomegar (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ omega (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(12/25+13/25*z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(12/25+13/25*z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(12/25+13/25*z)) (7/8)) := by
  apply Polys.closed Calc.LPomegar_ok (F:=fun x r z => omega (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(12/25+13/25*z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(12/25+13/25*z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(12/25+13/25*z)) (7/8))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LPomegar,val_omega,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLPomega (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ omega (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) := by
  exact span (f:=fun z => omega (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8))) (h:=12/25) (r:=13/25) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testLPomegal hx hr hz) (fun _ hz => testLPomegar hx hr hz) hz

lemma testLPdisc (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ disc (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) (bias (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r))) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) 1 := by
  apply Polys.closed Calc.LPdisc_ok (F:=fun x r z => disc (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) (bias (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r))) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) 1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LPdisc,val_disc,val_rear,val_bias,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLPHA0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkA (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) := by
  apply Polys.closed Calc.LPHA0_ok (F:=fun x r z => darkA (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LPHA0,val_darkA,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLPEA0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ short (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (darkA (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x)) := by
  apply Polys.closed Calc.LPEA0_ok (F:=fun x r z => short (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (darkA (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LPEA0,val_short,val_darkA,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLPHB0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkA (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) 1 := by
  apply Polys.closed Calc.LPHB0_ok (F:=fun x r z => darkA (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) 1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LPHB0,val_darkA,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLPEB0 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ long (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (darkA (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) 1) := by
  apply Polys.closed Calc.LPEB0_ok (F:=fun x r z => long (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (darkA (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) 1)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LPEB0,val_long,val_darkA,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLPHA1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkB (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) := by
  apply Polys.closed Calc.LPHA1_ok (F:=fun x r z => darkB (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LPHA1,val_darkB,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLPEA1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ short (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (darkB (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x)) := by
  apply Polys.closed Calc.LPEA1_ok (F:=fun x r z => short (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (darkB (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x))) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LPEA1,val_short,val_darkB,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLPHB1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ darkB (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) 1 := by
  apply Polys.closed Calc.LPHB1_ok (F:=fun x r z => darkB (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) 1) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LPHB1,val_darkB,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLPEB1l (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ long (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) (-(3/4*z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(3/4*z)) (7/8)) (darkB (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(3/4*z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(3/4*z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(3/4*z)) (7/8)) 1) := by
  apply Polys.closed Calc.LPEB1l_ok (F:=fun x r z => long (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) (-(3/4*z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(3/4*z)) (7/8)) (darkB (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(3/4*z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(3/4*z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(3/4*z)) (7/8)) 1)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LPEB1l,val_long,val_darkB,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLPEB1r (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ long (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) (-(3/4+1/4*z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(3/4+1/4*z)) (7/8)) (darkB (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(3/4+1/4*z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(3/4+1/4*z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(3/4+1/4*z)) (7/8)) 1) := by
  apply Polys.closed Calc.LPEB1r_ok (F:=fun x r z => long (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) (-(3/4+1/4*z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(3/4+1/4*z)) (7/8)) (darkB (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(3/4+1/4*z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(3/4+1/4*z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(3/4+1/4*z)) (7/8)) 1)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.LPEB1r,val_long,val_darkB,val_speed,val_rear,val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testLPEB1 (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤ long (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (darkB (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) 1) := by
  exact span (f:=fun z => long (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (darkB (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (rear (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) (speed (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (-(z)) (7/8)) 1)) (h:=3/4) (r:=1/4) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testLPEB1l hx hr hz) (fun _ hz => testLPEB1r hx hr hz) hz

lemma boxLP (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    Shade (2/5+(quota (3/4*r) ((3/4*r))-2/5)*x) (3/4*r) ((3/4*r)) (-(z)) (7/8) :=
  ⟨testLPlength hx hr hz,
    testLPomega hx hr hz,
    testLPdisc hx hr hz,
    testLPHA0 hx hr hz,
    testLPEA0 hx hr hz,
    testLPHB0 hx hr hz,
    testLPEB0 hx hr hz,
    testLPHA1 hx hr hz,
    testLPEA1 hx hr hz,
    testLPHB1 hx hr hz,
    testLPEB1 hx hr hz⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Tile

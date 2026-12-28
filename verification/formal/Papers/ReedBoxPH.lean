import Papers.ReedBitsPH
import Papers.ReedChecks
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
variable {r y x : ℝ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

lemma testPHLLA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 0 := by
  apply Polys.closed Calc.PHLLA_ok (F:=fun r y x => LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHLLA,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_cub,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHLRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 0 := by
  apply Polys.closed Calc.PHLRA_ok (F:=fun r y x => LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHLRA,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_cub,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHRRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 0 := by
  apply Polys.closed Calc.PHRRA_ok (F:=fun r y x => RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHRRA,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_cub,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHtipA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 0 := by
  apply Polys.closed Calc.PHtipA_ok (F:=fun r y x => tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHtipA,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_cub,val_tip,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHodeA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (32768) (0) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (grad (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 0 := by
  apply Polys.closed Calc.PHodeA_ok (F:=fun r y x => flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (32768) (0) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (grad (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHodeA,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_grad,val_cub,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHLLB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 0 := by
  apply Polys.closed Calc.PHLLB_ok (F:=fun r y x => 4*LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHLLB,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_cub,val_limit,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHLRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 0 := by
  apply Polys.closed Calc.PHLRB_ok (F:=fun r y x => 4*LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHLRB,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_cub,val_limit,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHRRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 0 := by
  apply Polys.closed Calc.PHRRB_ok (F:=fun r y x => 4*RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHRRB,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_cub,val_limit,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHtipB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 0 := by
  apply Polys.closed Calc.PHtipB_ok (F:=fun r y x => 4*tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHtipB,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_cub,val_limit,val_tip,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHodeB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (32768) (0) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (grad (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (32768) (0) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (grad (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (32768) (0) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (grad (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 0 := by
  apply Polys.closed Calc.PHodeB_ok (F:=fun r y x => 4*flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (32768) (0) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (grad (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (32768) (0) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (grad (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))-flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (32768) (0) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (grad (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHodeB,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_grad,val_cub,val_limit,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHLLC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y)))) := by
  apply Polys.closed Calc.PHLLC_ok (F:=fun r y x => LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHLLC,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_cub,val_limit,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHLRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y)))) := by
  apply Polys.closed Calc.PHLRC_ok (F:=fun r y x => LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHLRC,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_cub,val_limit,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHRRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y)))) := by
  apply Polys.closed Calc.PHRRC_ok (F:=fun r y x => RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHRRC,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_cub,val_limit,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHtipCL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) ((1/2*x)) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) ((1/2*x))) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y)))) := by
  apply Polys.closed Calc.PHtipCL_ok (F:=fun r y x => tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) ((1/2*x)) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) ((1/2*x))) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHtipCL,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_cub,val_limit,val_tip,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHtipCR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) ((1/2+1/2*x)) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) ((1/2+1/2*x))) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y)))) := by
  apply Polys.closed Calc.PHtipCR_ok (F:=fun r y x => tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) ((1/2+1/2*x)) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) ((1/2+1/2*x))) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHtipCR,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_cub,val_limit,val_tip,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHtipC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y)))) := by
  exact Tile.span (f:=fun x => tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) (x) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))) (h:=1/2) (r:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testPHtipCL hr hy hz) (fun _ hz => testPHtipCR hr hy hz) hx

lemma testPHodeCLL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3*r)))) (3/4*(y)) ((3/4*(y))) ((1/2*x)) (32768) (0) (cub (cPH0 ((1/3*r)) (y)) (cPH1 ((1/3*r)) (y)) (cPH2 ((1/3*r)) (y)) (cPH3 ((1/3*r)) (y)) ((1/2*x))) (grad (cPH1 ((1/3*r)) (y)) (cPH2 ((1/3*r)) (y)) (cPH3 ((1/3*r)) (y)) ((1/2*x))) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3*r)))) ((3/4*(y)))) := by
  apply Polys.closed Calc.PHodeCLL_ok (F:=fun r y x => flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3*r)))) (3/4*(y)) ((3/4*(y))) ((1/2*x)) (32768) (0) (cub (cPH0 ((1/3*r)) (y)) (cPH1 ((1/3*r)) (y)) (cPH2 ((1/3*r)) (y)) (cPH3 ((1/3*r)) (y)) ((1/2*x))) (grad (cPH1 ((1/3*r)) (y)) (cPH2 ((1/3*r)) (y)) (cPH3 ((1/3*r)) (y)) ((1/2*x))) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3*r)))) ((3/4*(y))))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHodeCLL,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_grad,val_cub,val_limit,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHodeCLRL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (3/4*((1/2*y))) ((3/4*((1/2*y))))*(2/5+3/5*((1/3*r)))) (3/4*((1/2*y))) ((3/4*((1/2*y)))) ((1/2+1/2*x)) (32768) (0) (cub (cPH0 ((1/3*r)) ((1/2*y))) (cPH1 ((1/3*r)) ((1/2*y))) (cPH2 ((1/3*r)) ((1/2*y))) (cPH3 ((1/3*r)) ((1/2*y))) ((1/2+1/2*x))) (grad (cPH1 ((1/3*r)) ((1/2*y))) (cPH2 ((1/3*r)) ((1/2*y))) (cPH3 ((1/3*r)) ((1/2*y))) ((1/2+1/2*x))) (limit (Tile.quota (3/4*((1/2*y))) ((3/4*((1/2*y))))*(2/5+3/5*((1/3*r)))) ((3/4*((1/2*y))))) := by
  apply Polys.closed Calc.PHodeCLRL_ok (F:=fun r y x => flow (Tile.quota (3/4*((1/2*y))) ((3/4*((1/2*y))))*(2/5+3/5*((1/3*r)))) (3/4*((1/2*y))) ((3/4*((1/2*y)))) ((1/2+1/2*x)) (32768) (0) (cub (cPH0 ((1/3*r)) ((1/2*y))) (cPH1 ((1/3*r)) ((1/2*y))) (cPH2 ((1/3*r)) ((1/2*y))) (cPH3 ((1/3*r)) ((1/2*y))) ((1/2+1/2*x))) (grad (cPH1 ((1/3*r)) ((1/2*y))) (cPH2 ((1/3*r)) ((1/2*y))) (cPH3 ((1/3*r)) ((1/2*y))) ((1/2+1/2*x))) (limit (Tile.quota (3/4*((1/2*y))) ((3/4*((1/2*y))))*(2/5+3/5*((1/3*r)))) ((3/4*((1/2*y)))))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHodeCLRL,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_grad,val_cub,val_limit,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHodeCLRR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (3/4*((1/2+1/2*y))) ((3/4*((1/2+1/2*y))))*(2/5+3/5*((1/3*r)))) (3/4*((1/2+1/2*y))) ((3/4*((1/2+1/2*y)))) ((1/2+1/2*x)) (32768) (0) (cub (cPH0 ((1/3*r)) ((1/2+1/2*y))) (cPH1 ((1/3*r)) ((1/2+1/2*y))) (cPH2 ((1/3*r)) ((1/2+1/2*y))) (cPH3 ((1/3*r)) ((1/2+1/2*y))) ((1/2+1/2*x))) (grad (cPH1 ((1/3*r)) ((1/2+1/2*y))) (cPH2 ((1/3*r)) ((1/2+1/2*y))) (cPH3 ((1/3*r)) ((1/2+1/2*y))) ((1/2+1/2*x))) (limit (Tile.quota (3/4*((1/2+1/2*y))) ((3/4*((1/2+1/2*y))))*(2/5+3/5*((1/3*r)))) ((3/4*((1/2+1/2*y))))) := by
  apply Polys.closed Calc.PHodeCLRR_ok (F:=fun r y x => flow (Tile.quota (3/4*((1/2+1/2*y))) ((3/4*((1/2+1/2*y))))*(2/5+3/5*((1/3*r)))) (3/4*((1/2+1/2*y))) ((3/4*((1/2+1/2*y)))) ((1/2+1/2*x)) (32768) (0) (cub (cPH0 ((1/3*r)) ((1/2+1/2*y))) (cPH1 ((1/3*r)) ((1/2+1/2*y))) (cPH2 ((1/3*r)) ((1/2+1/2*y))) (cPH3 ((1/3*r)) ((1/2+1/2*y))) ((1/2+1/2*x))) (grad (cPH1 ((1/3*r)) ((1/2+1/2*y))) (cPH2 ((1/3*r)) ((1/2+1/2*y))) (cPH3 ((1/3*r)) ((1/2+1/2*y))) ((1/2+1/2*x))) (limit (Tile.quota (3/4*((1/2+1/2*y))) ((3/4*((1/2+1/2*y))))*(2/5+3/5*((1/3*r)))) ((3/4*((1/2+1/2*y)))))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHodeCLRR,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_grad,val_cub,val_limit,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHodeCLR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3*r)))) (3/4*(y)) ((3/4*(y))) ((1/2+1/2*x)) (32768) (0) (cub (cPH0 ((1/3*r)) (y)) (cPH1 ((1/3*r)) (y)) (cPH2 ((1/3*r)) (y)) (cPH3 ((1/3*r)) (y)) ((1/2+1/2*x))) (grad (cPH1 ((1/3*r)) (y)) (cPH2 ((1/3*r)) (y)) (cPH3 ((1/3*r)) (y)) ((1/2+1/2*x))) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3*r)))) ((3/4*(y)))) := by
  exact Tile.span (f:=fun y => flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3*r)))) (3/4*(y)) ((3/4*(y))) ((1/2+1/2*x)) (32768) (0) (cub (cPH0 ((1/3*r)) (y)) (cPH1 ((1/3*r)) (y)) (cPH2 ((1/3*r)) (y)) (cPH3 ((1/3*r)) (y)) ((1/2+1/2*x))) (grad (cPH1 ((1/3*r)) (y)) (cPH2 ((1/3*r)) (y)) (cPH3 ((1/3*r)) (y)) ((1/2+1/2*x))) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3*r)))) ((3/4*(y))))) (h:=1/2) (r:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testPHodeCLRL hr hz hx) (fun _ hz => testPHodeCLRR hr hz hx) hy

lemma testPHodeCL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3*r)))) (3/4*(y)) ((3/4*(y))) (x) (32768) (0) (cub (cPH0 ((1/3*r)) (y)) (cPH1 ((1/3*r)) (y)) (cPH2 ((1/3*r)) (y)) (cPH3 ((1/3*r)) (y)) (x)) (grad (cPH1 ((1/3*r)) (y)) (cPH2 ((1/3*r)) (y)) (cPH3 ((1/3*r)) (y)) (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3*r)))) ((3/4*(y)))) := by
  exact Tile.span (f:=fun x => flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3*r)))) (3/4*(y)) ((3/4*(y))) (x) (32768) (0) (cub (cPH0 ((1/3*r)) (y)) (cPH1 ((1/3*r)) (y)) (cPH2 ((1/3*r)) (y)) (cPH3 ((1/3*r)) (y)) (x)) (grad (cPH1 ((1/3*r)) (y)) (cPH2 ((1/3*r)) (y)) (cPH3 ((1/3*r)) (y)) (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3*r)))) ((3/4*(y))))) (h:=1/2) (r:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testPHodeCLL hr hy hz) (fun _ hz => testPHodeCLR hr hy hz) hx

lemma testPHodeCRL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (3/4*((1/3*y))) ((3/4*((1/3*y))))*(2/5+3/5*((1/3+2/3*r)))) (3/4*((1/3*y))) ((3/4*((1/3*y)))) (x) (32768) (0) (cub (cPH0 ((1/3+2/3*r)) ((1/3*y))) (cPH1 ((1/3+2/3*r)) ((1/3*y))) (cPH2 ((1/3+2/3*r)) ((1/3*y))) (cPH3 ((1/3+2/3*r)) ((1/3*y))) (x)) (grad (cPH1 ((1/3+2/3*r)) ((1/3*y))) (cPH2 ((1/3+2/3*r)) ((1/3*y))) (cPH3 ((1/3+2/3*r)) ((1/3*y))) (x)) (limit (Tile.quota (3/4*((1/3*y))) ((3/4*((1/3*y))))*(2/5+3/5*((1/3+2/3*r)))) ((3/4*((1/3*y))))) := by
  apply Polys.closed Calc.PHodeCRL_ok (F:=fun r y x => flow (Tile.quota (3/4*((1/3*y))) ((3/4*((1/3*y))))*(2/5+3/5*((1/3+2/3*r)))) (3/4*((1/3*y))) ((3/4*((1/3*y)))) (x) (32768) (0) (cub (cPH0 ((1/3+2/3*r)) ((1/3*y))) (cPH1 ((1/3+2/3*r)) ((1/3*y))) (cPH2 ((1/3+2/3*r)) ((1/3*y))) (cPH3 ((1/3+2/3*r)) ((1/3*y))) (x)) (grad (cPH1 ((1/3+2/3*r)) ((1/3*y))) (cPH2 ((1/3+2/3*r)) ((1/3*y))) (cPH3 ((1/3+2/3*r)) ((1/3*y))) (x)) (limit (Tile.quota (3/4*((1/3*y))) ((3/4*((1/3*y))))*(2/5+3/5*((1/3+2/3*r)))) ((3/4*((1/3*y)))))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHodeCRL,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_grad,val_cub,val_limit,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHodeCRR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (3/4*((1/3+2/3*y))) ((3/4*((1/3+2/3*y))))*(2/5+3/5*((1/3+2/3*r)))) (3/4*((1/3+2/3*y))) ((3/4*((1/3+2/3*y)))) (x) (32768) (0) (cub (cPH0 ((1/3+2/3*r)) ((1/3+2/3*y))) (cPH1 ((1/3+2/3*r)) ((1/3+2/3*y))) (cPH2 ((1/3+2/3*r)) ((1/3+2/3*y))) (cPH3 ((1/3+2/3*r)) ((1/3+2/3*y))) (x)) (grad (cPH1 ((1/3+2/3*r)) ((1/3+2/3*y))) (cPH2 ((1/3+2/3*r)) ((1/3+2/3*y))) (cPH3 ((1/3+2/3*r)) ((1/3+2/3*y))) (x)) (limit (Tile.quota (3/4*((1/3+2/3*y))) ((3/4*((1/3+2/3*y))))*(2/5+3/5*((1/3+2/3*r)))) ((3/4*((1/3+2/3*y))))) := by
  apply Polys.closed Calc.PHodeCRR_ok (F:=fun r y x => flow (Tile.quota (3/4*((1/3+2/3*y))) ((3/4*((1/3+2/3*y))))*(2/5+3/5*((1/3+2/3*r)))) (3/4*((1/3+2/3*y))) ((3/4*((1/3+2/3*y)))) (x) (32768) (0) (cub (cPH0 ((1/3+2/3*r)) ((1/3+2/3*y))) (cPH1 ((1/3+2/3*r)) ((1/3+2/3*y))) (cPH2 ((1/3+2/3*r)) ((1/3+2/3*y))) (cPH3 ((1/3+2/3*r)) ((1/3+2/3*y))) (x)) (grad (cPH1 ((1/3+2/3*r)) ((1/3+2/3*y))) (cPH2 ((1/3+2/3*r)) ((1/3+2/3*y))) (cPH3 ((1/3+2/3*r)) ((1/3+2/3*y))) (x)) (limit (Tile.quota (3/4*((1/3+2/3*y))) ((3/4*((1/3+2/3*y))))*(2/5+3/5*((1/3+2/3*r)))) ((3/4*((1/3+2/3*y)))))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHodeCRR,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_grad,val_cub,val_limit,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHodeCR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3+2/3*r)))) (3/4*(y)) ((3/4*(y))) (x) (32768) (0) (cub (cPH0 ((1/3+2/3*r)) (y)) (cPH1 ((1/3+2/3*r)) (y)) (cPH2 ((1/3+2/3*r)) (y)) (cPH3 ((1/3+2/3*r)) (y)) (x)) (grad (cPH1 ((1/3+2/3*r)) (y)) (cPH2 ((1/3+2/3*r)) (y)) (cPH3 ((1/3+2/3*r)) (y)) (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3+2/3*r)))) ((3/4*(y)))) := by
  exact Tile.span (f:=fun y => flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3+2/3*r)))) (3/4*(y)) ((3/4*(y))) (x) (32768) (0) (cub (cPH0 ((1/3+2/3*r)) (y)) (cPH1 ((1/3+2/3*r)) (y)) (cPH2 ((1/3+2/3*r)) (y)) (cPH3 ((1/3+2/3*r)) (y)) (x)) (grad (cPH1 ((1/3+2/3*r)) (y)) (cPH2 ((1/3+2/3*r)) (y)) (cPH3 ((1/3+2/3*r)) (y)) (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*((1/3+2/3*r)))) ((3/4*(y))))) (h:=1/3) (r:=2/3)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testPHodeCRL hr hz hx) (fun _ hz => testPHodeCRR hr hz hx) hy

lemma testPHodeC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (32768) (0) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (grad (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y)))) := by
  exact Tile.span (f:=fun r => flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (32768) (0) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (grad (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) ((3/4*(y))))) (h:=1/3) (r:=2/3)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testPHodeCL hz hy hx) (fun _ hz => testPHodeCR hz hy hx) hr

lemma testPHnum (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) := by
  apply Polys.closed Calc.PHnum_ok (F:=fun r y x => (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHnum,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_cub,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPHinit (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ start (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (0)) := by
  apply Polys.closed Calc.PHinit_ok (F:=fun r y x => start (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PHinit,val_cPH3,val_cPH2,val_cPH1,val_cPH0,val_cub,val_start,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma boxPH (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    Bend (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5+3/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (32768) (0) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (grad (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (x)) (32768) (cub (cPH0 (r) (y)) (cPH1 (r) (y)) (cPH2 (r) (y)) (cPH3 (r) (y)) (0)) :=
  ⟨testPHLLA hr hy hx,
    testPHLRA hr hy hx,
    testPHRRA hr hy hx,
    testPHtipA hr hy hx,
    testPHodeA hr hy hx,
    testPHLLB hr hy hx,
    testPHLRB hr hy hx,
    testPHRRB hr hy hx,
    testPHtipB hr hy hx,
    testPHodeB hr hy hx,
    testPHLLC hr hy hx,
    testPHLRC hr hy hx,
    testPHRRC hr hy hx,
    testPHtipC hr hy hx,
    testPHodeC hr hy hx,
    testPHnum hr hy hx,
    testPHinit hr hy hx⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Reed

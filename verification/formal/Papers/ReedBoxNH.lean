import Papers.ReedBitsNH
import Papers.ReedChecks
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
variable {r y x : ℝ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

lemma testNHLLA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 0 := by
  apply Polys.closed Calc.NHLLA_ok (F:=fun r y x => LL (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHLLA,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_cub,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHLRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 0 := by
  apply Polys.closed Calc.NHLRA_ok (F:=fun r y x => LR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHLRA,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_cub,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHRRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 0 := by
  apply Polys.closed Calc.NHRRA_ok (F:=fun r y x => RR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHRRA,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_cub,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHtipA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ tip (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 0 := by
  apply Polys.closed Calc.NHtipA_ok (F:=fun r y x => tip (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHtipA,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_cub,val_tip,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHodeA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (0) (x) (32768) (0) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (grad (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 0 := by
  apply Polys.closed Calc.NHodeA_ok (F:=fun r y x => flow (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (0) (x) (32768) (0) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (grad (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHodeA,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_grad,val_cub,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHLLB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LL (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 0 := by
  apply Polys.closed Calc.NHLLB_ok (F:=fun r y x => 4*LL (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHLLB,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_cub,val_limit,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHLRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 0 := by
  apply Polys.closed Calc.NHLRB_ok (F:=fun r y x => 4*LR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHLRB,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_cub,val_limit,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHRRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*RR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 0 := by
  apply Polys.closed Calc.NHRRB_ok (F:=fun r y x => 4*RR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHRRB,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_cub,val_limit,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHtipB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*tip (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (1/2*limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-tip (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-tip (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 0 := by
  apply Polys.closed Calc.NHtipB_ok (F:=fun r y x => 4*tip (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (1/2*limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-tip (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-tip (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHtipB,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_cub,val_limit,val_tip,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHodeB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*flow (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (0) (x) (32768) (0) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (grad (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (1/2*limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-flow (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (0) (x) (32768) (0) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (grad (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-flow (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (0) (x) (32768) (0) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (grad (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 0 := by
  apply Polys.closed Calc.NHodeB_ok (F:=fun r y x => 4*flow (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (0) (x) (32768) (0) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (grad (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (1/2*limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-flow (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (0) (x) (32768) (0) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (grad (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))-flow (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (0) (x) (32768) (0) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (grad (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHodeB,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_grad,val_cub,val_limit,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHLLC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0)) := by
  apply Polys.closed Calc.NHLLC_ok (F:=fun r y x => LL (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHLLC,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_cub,val_limit,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHLRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0)) := by
  apply Polys.closed Calc.NHLRC_ok (F:=fun r y x => LR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHLRC,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_cub,val_limit,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHRRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0)) := by
  apply Polys.closed Calc.NHRRC_ok (F:=fun r y x => RR (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHRRC,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_cub,val_limit,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHtipCL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ tip (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) ((1/2*x)) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) ((1/2*x))) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0)) := by
  apply Polys.closed Calc.NHtipCL_ok (F:=fun r y x => tip (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) ((1/2*x)) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) ((1/2*x))) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHtipCL,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_cub,val_limit,val_tip,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHtipCR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ tip (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) ((1/2+1/2*x)) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) ((1/2+1/2*x))) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0)) := by
  apply Polys.closed Calc.NHtipCR_ok (F:=fun r y x => tip (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) ((1/2+1/2*x)) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) ((1/2+1/2*x))) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHtipCR,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_cub,val_limit,val_tip,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHtipC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ tip (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0)) := by
  exact Tile.span (f:=fun x => tip (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (x) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))) (h:=1/2) (r:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testNHtipCL hr hy hz) (fun _ hz => testNHtipCR hr hy hz) hx

lemma testNHodeCLLL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (((5/8*y))-1) (0)*(2/5+3/5*((3/4*(1/2*r))))) (((5/8*y))-1) (0) (x) (32768) (0) (cub (cNH0 ((3/4*(1/2*r))) ((5/8*y))) (cNH1 ((3/4*(1/2*r))) ((5/8*y))) (cNH2 ((3/4*(1/2*r))) ((5/8*y))) (cNH3 ((3/4*(1/2*r))) ((5/8*y))) (x)) (grad (cNH1 ((3/4*(1/2*r))) ((5/8*y))) (cNH2 ((3/4*(1/2*r))) ((5/8*y))) (cNH3 ((3/4*(1/2*r))) ((5/8*y))) (x)) (limit (Tile.quota (((5/8*y))-1) (0)*(2/5+3/5*((3/4*(1/2*r))))) (0)) := by
  apply Polys.closed Calc.NHodeCLLL_ok (F:=fun r y x => flow (Tile.quota (((5/8*y))-1) (0)*(2/5+3/5*((3/4*(1/2*r))))) (((5/8*y))-1) (0) (x) (32768) (0) (cub (cNH0 ((3/4*(1/2*r))) ((5/8*y))) (cNH1 ((3/4*(1/2*r))) ((5/8*y))) (cNH2 ((3/4*(1/2*r))) ((5/8*y))) (cNH3 ((3/4*(1/2*r))) ((5/8*y))) (x)) (grad (cNH1 ((3/4*(1/2*r))) ((5/8*y))) (cNH2 ((3/4*(1/2*r))) ((5/8*y))) (cNH3 ((3/4*(1/2*r))) ((5/8*y))) (x)) (limit (Tile.quota (((5/8*y))-1) (0)*(2/5+3/5*((3/4*(1/2*r))))) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHodeCLLL,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_grad,val_cub,val_limit,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHodeCLLR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (((5/8*y))-1) (0)*(2/5+3/5*((3/4*(1/2+1/2*r))))) (((5/8*y))-1) (0) (x) (32768) (0) (cub (cNH0 ((3/4*(1/2+1/2*r))) ((5/8*y))) (cNH1 ((3/4*(1/2+1/2*r))) ((5/8*y))) (cNH2 ((3/4*(1/2+1/2*r))) ((5/8*y))) (cNH3 ((3/4*(1/2+1/2*r))) ((5/8*y))) (x)) (grad (cNH1 ((3/4*(1/2+1/2*r))) ((5/8*y))) (cNH2 ((3/4*(1/2+1/2*r))) ((5/8*y))) (cNH3 ((3/4*(1/2+1/2*r))) ((5/8*y))) (x)) (limit (Tile.quota (((5/8*y))-1) (0)*(2/5+3/5*((3/4*(1/2+1/2*r))))) (0)) := by
  apply Polys.closed Calc.NHodeCLLR_ok (F:=fun r y x => flow (Tile.quota (((5/8*y))-1) (0)*(2/5+3/5*((3/4*(1/2+1/2*r))))) (((5/8*y))-1) (0) (x) (32768) (0) (cub (cNH0 ((3/4*(1/2+1/2*r))) ((5/8*y))) (cNH1 ((3/4*(1/2+1/2*r))) ((5/8*y))) (cNH2 ((3/4*(1/2+1/2*r))) ((5/8*y))) (cNH3 ((3/4*(1/2+1/2*r))) ((5/8*y))) (x)) (grad (cNH1 ((3/4*(1/2+1/2*r))) ((5/8*y))) (cNH2 ((3/4*(1/2+1/2*r))) ((5/8*y))) (cNH3 ((3/4*(1/2+1/2*r))) ((5/8*y))) (x)) (limit (Tile.quota (((5/8*y))-1) (0)*(2/5+3/5*((3/4*(1/2+1/2*r))))) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHodeCLLR,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_grad,val_cub,val_limit,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHodeCLL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (((5/8*y))-1) (0)*(2/5+3/5*((3/4*r)))) (((5/8*y))-1) (0) (x) (32768) (0) (cub (cNH0 ((3/4*r)) ((5/8*y))) (cNH1 ((3/4*r)) ((5/8*y))) (cNH2 ((3/4*r)) ((5/8*y))) (cNH3 ((3/4*r)) ((5/8*y))) (x)) (grad (cNH1 ((3/4*r)) ((5/8*y))) (cNH2 ((3/4*r)) ((5/8*y))) (cNH3 ((3/4*r)) ((5/8*y))) (x)) (limit (Tile.quota (((5/8*y))-1) (0)*(2/5+3/5*((3/4*r)))) (0)) := by
  exact Tile.span (f:=fun r => flow (Tile.quota (((5/8*y))-1) (0)*(2/5+3/5*((3/4*r)))) (((5/8*y))-1) (0) (x) (32768) (0) (cub (cNH0 ((3/4*r)) ((5/8*y))) (cNH1 ((3/4*r)) ((5/8*y))) (cNH2 ((3/4*r)) ((5/8*y))) (cNH3 ((3/4*r)) ((5/8*y))) (x)) (grad (cNH1 ((3/4*r)) ((5/8*y))) (cNH2 ((3/4*r)) ((5/8*y))) (cNH3 ((3/4*r)) ((5/8*y))) (x)) (limit (Tile.quota (((5/8*y))-1) (0)*(2/5+3/5*((3/4*r)))) (0))) (h:=1/2) (r:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testNHodeCLLL hz hy hx) (fun _ hz => testNHodeCLLR hz hy hx) hr

lemma testNHodeCLR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (((5/8+3/8*y))-1) (0)*(2/5+3/5*((3/4*r)))) (((5/8+3/8*y))-1) (0) (x) (32768) (0) (cub (cNH0 ((3/4*r)) ((5/8+3/8*y))) (cNH1 ((3/4*r)) ((5/8+3/8*y))) (cNH2 ((3/4*r)) ((5/8+3/8*y))) (cNH3 ((3/4*r)) ((5/8+3/8*y))) (x)) (grad (cNH1 ((3/4*r)) ((5/8+3/8*y))) (cNH2 ((3/4*r)) ((5/8+3/8*y))) (cNH3 ((3/4*r)) ((5/8+3/8*y))) (x)) (limit (Tile.quota (((5/8+3/8*y))-1) (0)*(2/5+3/5*((3/4*r)))) (0)) := by
  apply Polys.closed Calc.NHodeCLR_ok (F:=fun r y x => flow (Tile.quota (((5/8+3/8*y))-1) (0)*(2/5+3/5*((3/4*r)))) (((5/8+3/8*y))-1) (0) (x) (32768) (0) (cub (cNH0 ((3/4*r)) ((5/8+3/8*y))) (cNH1 ((3/4*r)) ((5/8+3/8*y))) (cNH2 ((3/4*r)) ((5/8+3/8*y))) (cNH3 ((3/4*r)) ((5/8+3/8*y))) (x)) (grad (cNH1 ((3/4*r)) ((5/8+3/8*y))) (cNH2 ((3/4*r)) ((5/8+3/8*y))) (cNH3 ((3/4*r)) ((5/8+3/8*y))) (x)) (limit (Tile.quota (((5/8+3/8*y))-1) (0)*(2/5+3/5*((3/4*r)))) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHodeCLR,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_grad,val_cub,val_limit,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHodeCL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota ((y)-1) (0)*(2/5+3/5*((3/4*r)))) ((y)-1) (0) (x) (32768) (0) (cub (cNH0 ((3/4*r)) (y)) (cNH1 ((3/4*r)) (y)) (cNH2 ((3/4*r)) (y)) (cNH3 ((3/4*r)) (y)) (x)) (grad (cNH1 ((3/4*r)) (y)) (cNH2 ((3/4*r)) (y)) (cNH3 ((3/4*r)) (y)) (x)) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*((3/4*r)))) (0)) := by
  exact Tile.span (f:=fun y => flow (Tile.quota ((y)-1) (0)*(2/5+3/5*((3/4*r)))) ((y)-1) (0) (x) (32768) (0) (cub (cNH0 ((3/4*r)) (y)) (cNH1 ((3/4*r)) (y)) (cNH2 ((3/4*r)) (y)) (cNH3 ((3/4*r)) (y)) (x)) (grad (cNH1 ((3/4*r)) (y)) (cNH2 ((3/4*r)) (y)) (cNH3 ((3/4*r)) (y)) (x)) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*((3/4*r)))) (0))) (h:=5/8) (r:=3/8)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testNHodeCLL hr hz hx) (fun _ hz => testNHodeCLR hr hz hx) hy

lemma testNHodeCR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota ((y)-1) (0)*(2/5+3/5*((3/4+1/4*r)))) ((y)-1) (0) (x) (32768) (0) (cub (cNH0 ((3/4+1/4*r)) (y)) (cNH1 ((3/4+1/4*r)) (y)) (cNH2 ((3/4+1/4*r)) (y)) (cNH3 ((3/4+1/4*r)) (y)) (x)) (grad (cNH1 ((3/4+1/4*r)) (y)) (cNH2 ((3/4+1/4*r)) (y)) (cNH3 ((3/4+1/4*r)) (y)) (x)) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*((3/4+1/4*r)))) (0)) := by
  apply Polys.closed Calc.NHodeCR_ok (F:=fun r y x => flow (Tile.quota ((y)-1) (0)*(2/5+3/5*((3/4+1/4*r)))) ((y)-1) (0) (x) (32768) (0) (cub (cNH0 ((3/4+1/4*r)) (y)) (cNH1 ((3/4+1/4*r)) (y)) (cNH2 ((3/4+1/4*r)) (y)) (cNH3 ((3/4+1/4*r)) (y)) (x)) (grad (cNH1 ((3/4+1/4*r)) (y)) (cNH2 ((3/4+1/4*r)) (y)) (cNH3 ((3/4+1/4*r)) (y)) (x)) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*((3/4+1/4*r)))) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHodeCR,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_grad,val_cub,val_limit,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHodeC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (0) (x) (32768) (0) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (grad (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0)) := by
  exact Tile.span (f:=fun r => flow (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (0) (x) (32768) (0) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (grad (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (limit (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (0))) (h:=3/4) (r:=1/4)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testNHodeCL hz hy hx) (fun _ hz => testNHodeCR hz hy hx) hr

lemma testNHnum (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) := by
  apply Polys.closed Calc.NHnum_ok (F:=fun r y x => (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHnum,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_cub,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNHinit (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ start (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (0)) := by
  apply Polys.closed Calc.NHinit_ok (F:=fun r y x => start (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NHinit,val_cNH3,val_cNH2,val_cNH1,val_cNH0,val_cub,val_start,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma boxNH (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    Bend (Tile.quota ((y)-1) (0)*(2/5+3/5*(r))) ((y)-1) (0) (x) (32768) (0) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (grad (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (x)) (32768) (cub (cNH0 (r) (y)) (cNH1 (r) (y)) (cNH2 (r) (y)) (cNH3 (r) (y)) (0)) :=
  ⟨testNHLLA hr hy hx,
    testNHLRA hr hy hx,
    testNHRRA hr hy hx,
    testNHtipA hr hy hx,
    testNHodeA hr hy hx,
    testNHLLB hr hy hx,
    testNHLRB hr hy hx,
    testNHRRB hr hy hx,
    testNHtipB hr hy hx,
    testNHodeB hr hy hx,
    testNHLLC hr hy hx,
    testNHLRC hr hy hx,
    testNHRRC hr hy hx,
    testNHtipC hr hy hx,
    testNHodeC hr hy hx,
    testNHnum hr hy hx,
    testNHinit hr hy hx⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Reed

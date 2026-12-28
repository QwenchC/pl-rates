import Papers.ReedBitsNS
import Papers.ReedChecks
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
variable {r y x : ℝ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

lemma testNSLLA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 0 := by
  apply Polys.closed Calc.NSLLA_ok (F:=fun r y x => LL (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSLLA,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSLRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 0 := by
  apply Polys.closed Calc.NSLRA_ok (F:=fun r y x => LR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSLRA,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSRRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 0 := by
  apply Polys.closed Calc.NSRRA_ok (F:=fun r y x => RR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSRRA,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNStipA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ tip (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 0 := by
  apply Polys.closed Calc.NStipA_ok (F:=fun r y x => tip (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NStipA,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_tip,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSodeA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (0) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (slope (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (grad (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 0 := by
  apply Polys.closed Calc.NSodeA_ok (F:=fun r y x => flow (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (0) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (slope (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (grad (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSodeA,val_cNS2,val_cNS1,val_cNS0,val_grad,val_cub,val_slope,val_roof,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSLLBL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LL (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 0 := by
  apply Polys.closed Calc.NSLLBL_ok (F:=fun r y x => 4*LL (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSLLBL,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_limit,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSLLBR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LL (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 0 := by
  apply Polys.closed Calc.NSLLBR_ok (F:=fun r y x => 4*LL (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSLLBR,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_limit,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSLLB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LL (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 0 := by
  exact Tile.span (f:=fun r => 4*LL (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-LL (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 0) (h:=1/2) (r:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testNSLLBL hz hy hx) (fun _ hz => testNSLLBR hz hy hx) hr

lemma testNSLRBL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LR (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 0 := by
  apply Polys.closed Calc.NSLRBL_ok (F:=fun r y x => 4*LR (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSLRBL,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_limit,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSLRBR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LR (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 0 := by
  apply Polys.closed Calc.NSLRBR_ok (F:=fun r y x => 4*LR (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSLRBR,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_limit,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSLRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 0 := by
  exact Tile.span (f:=fun r => 4*LR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-LR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 0) (h:=1/2) (r:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testNSLRBL hz hy hx) (fun _ hz => testNSLRBR hz hy hx) hr

lemma testNSRRBL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*RR (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 0 := by
  apply Polys.closed Calc.NSRRBL_ok (F:=fun r y x => 4*RR (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2*r)))) (x) 4) (cub (cNS0 ((1/2*r)) (y)) (cNS1 ((1/2*r)) (y)) (cNS2 ((1/2*r)) (y)) 0 (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSRRBL,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_limit,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSRRBR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*RR (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 0 := by
  apply Polys.closed Calc.NSRRBR_ok (F:=fun r y x => 4*RR (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*((1/2+1/2*r)))) (x) 4) (cub (cNS0 ((1/2+1/2*r)) (y)) (cNS1 ((1/2+1/2*r)) (y)) (cNS2 ((1/2+1/2*r)) (y)) 0 (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSRRBR,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_limit,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSRRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*RR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 0 := by
  exact Tile.span (f:=fun r => 4*RR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-RR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 0) (h:=1/2) (r:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testNSRRBL hz hy hx) (fun _ hz => testNSRRBR hz hy hx) hr

lemma testNStipB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*tip (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-tip (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-tip (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 0 := by
  apply Polys.closed Calc.NStipB_ok (F:=fun r y x => 4*tip (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-tip (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-tip (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NStipB,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_limit,val_tip,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSodeB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*flow (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (0) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (slope (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (grad (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-flow (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (0) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (slope (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (grad (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-flow (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (0) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (slope (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (grad (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 0 := by
  apply Polys.closed Calc.NSodeB_ok (F:=fun r y x => 4*flow (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (0) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (slope (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (grad (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (1/2*limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-flow (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (0) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (slope (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (grad (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))-flow (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (0) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (slope (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (grad (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSodeB,val_cNS2,val_cNS1,val_cNS0,val_grad,val_cub,val_slope,val_roof,val_limit,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSLLC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0)) := by
  apply Polys.closed Calc.NSLLC_ok (F:=fun r y x => LL (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSLLC,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_limit,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSLRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0)) := by
  apply Polys.closed Calc.NSLRC_ok (F:=fun r y x => LR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSLRC,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_limit,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSRRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0)) := by
  apply Polys.closed Calc.NSRRC_ok (F:=fun r y x => RR (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSRRC,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_limit,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNStipC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ tip (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0)) := by
  apply Polys.closed Calc.NStipC_ok (F:=fun r y x => tip (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NStipC,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_limit,val_tip,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSodeC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (0) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (slope (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (grad (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0)) := by
  apply Polys.closed Calc.NSodeC_ok (F:=fun r y x => flow (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (0) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (slope (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (grad (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (limit (Tile.quota ((y)-1) (0)*(2/5*(r))) (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSodeC,val_cNS2,val_cNS1,val_cNS0,val_grad,val_cub,val_slope,val_roof,val_limit,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSnum (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) := by
  apply Polys.closed Calc.NSnum_ok (F:=fun r y x => (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSnum,val_cNS2,val_cNS1,val_cNS0,val_cub,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testNSinit (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ start (Tile.quota ((y)-1) (0)*(2/5*(r))) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (0) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (0)) := by
  apply Polys.closed Calc.NSinit_ok (F:=fun r y x => start (Tile.quota ((y)-1) (0)*(2/5*(r))) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (0) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.NSinit,val_cNS2,val_cNS1,val_cNS0,val_cub,val_roof,val_start,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma boxNS (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    Bend (Tile.quota ((y)-1) (0)*(2/5*(r))) ((y)-1) (0) (x) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (slope (Tile.quota ((y)-1) (0)*(2/5*(r))) (x) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (grad (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (x)) (roof (Tile.quota ((y)-1) (0)*(2/5*(r))) (0) 4) (cub (cNS0 (r) (y)) (cNS1 (r) (y)) (cNS2 (r) (y)) 0 (0)) :=
  ⟨testNSLLA hr hy hx,
    testNSLRA hr hy hx,
    testNSRRA hr hy hx,
    testNStipA hr hy hx,
    testNSodeA hr hy hx,
    testNSLLB hr hy hx,
    testNSLRB hr hy hx,
    testNSRRB hr hy hx,
    testNStipB hr hy hx,
    testNSodeB hr hy hx,
    testNSLLC hr hy hx,
    testNSLRC hr hy hx,
    testNSRRC hr hy hx,
    testNStipC hr hy hx,
    testNSodeC hr hy hx,
    testNSnum hr hy hx,
    testNSinit hr hy hx⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Reed

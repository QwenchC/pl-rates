import Papers.ReedBitsPS
import Papers.ReedChecks
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
variable {r y x : ℝ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

lemma testPSLLA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 0 := by
  apply Polys.closed Calc.PSLLA_ok (F:=fun r y x => LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PSLLA,val_cPS2,val_cPS1,val_cPS0,val_cub,val_roof,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPSLRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 0 := by
  apply Polys.closed Calc.PSLRA_ok (F:=fun r y x => LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PSLRA,val_cPS2,val_cPS1,val_cPS0,val_cub,val_roof,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPSRRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 0 := by
  apply Polys.closed Calc.PSRRA_ok (F:=fun r y x => RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PSRRA,val_cPS2,val_cPS1,val_cPS0,val_cub,val_roof,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPStipA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 0 := by
  apply Polys.closed Calc.PStipA_ok (F:=fun r y x => tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PStipA,val_cPS2,val_cPS1,val_cPS0,val_cub,val_roof,val_tip,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPSodeA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (slope (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (grad (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 0 := by
  apply Polys.closed Calc.PSodeA_ok (F:=fun r y x => flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (slope (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (grad (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PSodeA,val_cPS2,val_cPS1,val_cPS0,val_grad,val_cub,val_slope,val_roof,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPSLLB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 0 := by
  apply Polys.closed Calc.PSLLB_ok (F:=fun r y x => 4*LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PSLLB,val_cPS2,val_cPS1,val_cPS0,val_cub,val_roof,val_limit,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPSLRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 0 := by
  apply Polys.closed Calc.PSLRB_ok (F:=fun r y x => 4*LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PSLRB,val_cPS2,val_cPS1,val_cPS0,val_cub,val_roof,val_limit,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPSRRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 0 := by
  apply Polys.closed Calc.PSRRB_ok (F:=fun r y x => 4*RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PSRRB,val_cPS2,val_cPS1,val_cPS0,val_cub,val_roof,val_limit,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPStipB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 0 := by
  apply Polys.closed Calc.PStipB_ok (F:=fun r y x => 4*tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PStipB,val_cPS2,val_cPS1,val_cPS0,val_cub,val_roof,val_limit,val_tip,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPSodeB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (slope (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (grad (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (slope (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (grad (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (slope (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (grad (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 0 := by
  apply Polys.closed Calc.PSodeB_ok (F:=fun r y x => 4*flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (slope (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (grad (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (1/2*limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (slope (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (grad (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))-flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (slope (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (grad (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PSodeB,val_cPS2,val_cPS1,val_cPS0,val_grad,val_cub,val_slope,val_roof,val_limit,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPSLLC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y)))) := by
  apply Polys.closed Calc.PSLLC_ok (F:=fun r y x => LL (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PSLLC,val_cPS2,val_cPS1,val_cPS0,val_cub,val_roof,val_limit,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPSLRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y)))) := by
  apply Polys.closed Calc.PSLRC_ok (F:=fun r y x => LR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PSLRC,val_cPS2,val_cPS1,val_cPS0,val_cub,val_roof,val_limit,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPSRRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y)))) := by
  apply Polys.closed Calc.PSRRC_ok (F:=fun r y x => RR (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) 1 (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PSRRC,val_cPS2,val_cPS1,val_cPS0,val_cub,val_roof,val_limit,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPStipC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y)))) := by
  apply Polys.closed Calc.PStipC_ok (F:=fun r y x => tip (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PStipC,val_cPS2,val_cPS1,val_cPS0,val_cub,val_roof,val_limit,val_tip,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPSodeC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (slope (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (grad (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y)))) := by
  apply Polys.closed Calc.PSodeC_ok (F:=fun r y x => flow (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (slope (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (grad (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (limit (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) ((3/4*(y))))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PSodeC,val_cPS2,val_cPS1,val_cPS0,val_grad,val_cub,val_slope,val_roof,val_limit,val_flow,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPSnum (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) := by
  apply Polys.closed Calc.PSnum_ok (F:=fun r y x => (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PSnum,val_cPS2,val_cPS1,val_cPS0,val_cub,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testPSinit (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ start (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (0) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (0)) := by
  apply Polys.closed Calc.PSinit_ok (F:=fun r y x => start (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (0) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.PSinit,val_cPS2,val_cPS1,val_cPS0,val_cub,val_roof,val_start,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma boxPS (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    Bend (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (3/4*(y)) ((3/4*(y))) (x) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (slope (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (x) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (grad (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (x)) (roof (Tile.quota (3/4*(y)) ((3/4*(y)))*(2/5*(r))) (0) 4) (cub (cPS0 (r) (y)) (cPS1 (r) (y)) (cPS2 (r) (y)) 0 (0)) :=
  ⟨testPSLLA hr hy hx,
    testPSLRA hr hy hx,
    testPSRRA hr hy hx,
    testPStipA hr hy hx,
    testPSodeA hr hy hx,
    testPSLLB hr hy hx,
    testPSLRB hr hy hx,
    testPSRRB hr hy hx,
    testPStipB hr hy hx,
    testPSodeB hr hy hx,
    testPSLLC hr hy hx,
    testPSLRC hr hy hx,
    testPSRRC hr hy hx,
    testPStipC hr hy hx,
    testPSodeC hr hy hx,
    testPSnum hr hy hx,
    testPSinit hr hy hx⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Reed

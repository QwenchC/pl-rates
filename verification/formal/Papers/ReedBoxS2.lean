import Papers.ReedBitsS2
import Papers.ReedChecks
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
variable {r y x : ℝ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

lemma testS2LLA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S2LLA_ok (F:=fun r y x => LL (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S2LLA,val_flat,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS2LRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S2LRA_ok (F:=fun r y x => LR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S2LRA,val_flat,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS2RRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S2RRA_ok (F:=fun r y x => RR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S2RRA,val_flat,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS2LLB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LL (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (1/2*((Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r))+1)) 0-LL (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) 1 0-LL (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S2LLB_ok (F:=fun r y x => 4*LL (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (1/2*((Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r))+1)) 0-LL (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) 1 0-LL (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S2LLB,val_flat,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS2LRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (1/2*((Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r))+1)) 0-LR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) 1 0-LR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S2LRB_ok (F:=fun r y x => 4*LR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (1/2*((Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r))+1)) 0-LR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) 1 0-LR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S2LRB,val_flat,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS2RRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*RR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (1/2*((Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r))+1)) 0-RR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) 1 0-RR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S2RRB_ok (F:=fun r y x => 4*RR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (1/2*((Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r))+1)) 0-RR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) 1 0-RR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S2RRB,val_flat,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS2LLC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) 1 0 := by
  apply Polys.closed Calc.S2LLC_ok (F:=fun r y x => LL (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S2LLC,val_flat,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS2LRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) 1 0 := by
  apply Polys.closed Calc.S2LRC_ok (F:=fun r y x => LR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S2LRC,val_flat,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS2RRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) 1 0 := by
  apply Polys.closed Calc.S2RRC_ok (F:=fun r y x => RR (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S2RRC,val_flat,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS2num (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ (1-(x)) := by
  apply Polys.closed Calc.S2num_ok (F:=fun r y x => (1-(x))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S2num,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS2init (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ start (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (0) (1)) (1-(0)) := by
  apply Polys.closed Calc.S2init_ok (F:=fun r y x => start (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (0) (1)) (1-(0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S2init,val_start,val_flat,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS2odeL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) ((1/16+3/16*(y))) ((1/2*x)) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) ((1/2*x)) (1)) (df (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) ((1/2*x)) (1)) (1-((1/2*x))) (-1) := by
  apply Polys.closed Calc.S2odeL_ok (F:=fun r y x => energy (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) ((1/16+3/16*(y))) ((1/2*x)) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) ((1/2*x)) (1)) (df (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) ((1/2*x)) (1)) (1-((1/2*x))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S2odeL,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS2odeR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) ((1/16+3/16*(y))) ((1/2+1/2*x)) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) ((1/2+1/2*x)) (1)) (df (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) ((1/2+1/2*x)) (1)) (1-((1/2+1/2*x))) (-1) := by
  apply Polys.closed Calc.S2odeR_ok (F:=fun r y x => energy (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) ((1/16+3/16*(y))) ((1/2+1/2*x)) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) ((1/2+1/2*x)) (1)) (df (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) ((1/2+1/2*x)) (1)) (1-((1/2+1/2*x))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S2odeR,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS2ode (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) ((1/16+3/16*(y))) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (df (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (-1) := by
  exact Tile.span (f:=fun x => energy (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) ((1/16+3/16*(y))) (x) (flat (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (df (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (x) (1)) (1-(x)) (-1)) (h:=1/2) (r:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testS2odeL hr hy hz) (fun _ hz => testS2odeR hr hy hz) hx

lemma testS2disc (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ guard (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (1) := by
  apply Polys.closed Calc.S2disc_ok (F:=fun r y x => guard (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) (x) (1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S2disc,val_guard,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma boxS2 (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    Line (Tile.quota (1/16+3/16*(y)) ((1/16+3/16*(y)))*(r)) (1/16+3/16*(y)) ((1/16+3/16*(y))) (x) (1) :=
  ⟨testS2LLA hr hy hx,
    testS2LRA hr hy hx,
    testS2RRA hr hy hx,
    testS2LLB hr hy hx,
    testS2LRB hr hy hx,
    testS2RRB hr hy hx,
    testS2LLC hr hy hx,
    testS2LRC hr hy hx,
    testS2RRC hr hy hx,
    testS2num hr hy hx,
    testS2init hr hy hx,
    testS2ode hr hy hx,
    testS2disc hr hy hx⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Reed

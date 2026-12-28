import Papers.ReedBitsS0
import Papers.ReedChecks
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
variable {r y x : ℝ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

lemma testS0LLA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (Tile.quota ((y)-1) (0)*(r)) 0 := by
  apply Polys.closed Calc.S0LLA_ok (F:=fun r y x => LL (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (Tile.quota ((y)-1) (0)*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0LLA,val_flat,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0LRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (Tile.quota ((y)-1) (0)*(r)) 0 := by
  apply Polys.closed Calc.S0LRA_ok (F:=fun r y x => LR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (Tile.quota ((y)-1) (0)*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0LRA,val_flat,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0RRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (Tile.quota ((y)-1) (0)*(r)) 0 := by
  apply Polys.closed Calc.S0RRA_ok (F:=fun r y x => RR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (Tile.quota ((y)-1) (0)*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0RRA,val_flat,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0LLB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LL (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (1/2*((Tile.quota ((y)-1) (0)*(r))+1)) 0-LL (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) 1 0-LL (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (Tile.quota ((y)-1) (0)*(r)) 0 := by
  apply Polys.closed Calc.S0LLB_ok (F:=fun r y x => 4*LL (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (1/2*((Tile.quota ((y)-1) (0)*(r))+1)) 0-LL (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) 1 0-LL (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (Tile.quota ((y)-1) (0)*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0LLB,val_flat,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0LRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (1/2*((Tile.quota ((y)-1) (0)*(r))+1)) 0-LR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) 1 0-LR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (Tile.quota ((y)-1) (0)*(r)) 0 := by
  apply Polys.closed Calc.S0LRB_ok (F:=fun r y x => 4*LR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (1/2*((Tile.quota ((y)-1) (0)*(r))+1)) 0-LR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) 1 0-LR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (Tile.quota ((y)-1) (0)*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0LRB,val_flat,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0RRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*RR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (1/2*((Tile.quota ((y)-1) (0)*(r))+1)) 0-RR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) 1 0-RR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (Tile.quota ((y)-1) (0)*(r)) 0 := by
  apply Polys.closed Calc.S0RRB_ok (F:=fun r y x => 4*RR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (1/2*((Tile.quota ((y)-1) (0)*(r))+1)) 0-RR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) 1 0-RR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (Tile.quota ((y)-1) (0)*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0RRB,val_flat,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0LLC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) 1 0 := by
  apply Polys.closed Calc.S0LLC_ok (F:=fun r y x => LL (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0LLC,val_flat,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0LRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) 1 0 := by
  apply Polys.closed Calc.S0LRC_ok (F:=fun r y x => LR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0LRC,val_flat,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0RRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) 1 0 := by
  apply Polys.closed Calc.S0RRC_ok (F:=fun r y x => RR (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0RRC,val_flat,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0num (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ (1-(x)) := by
  apply Polys.closed Calc.S0num_ok (F:=fun r y x => (1-(x))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0num,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0init (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ start (Tile.quota ((y)-1) (0)*(r)) (flat (Tile.quota ((y)-1) (0)*(r)) (0) (3/2)) (1-(0)) := by
  apply Polys.closed Calc.S0init_ok (F:=fun r y x => start (Tile.quota ((y)-1) (0)*(r)) (flat (Tile.quota ((y)-1) (0)*(r)) (0) (3/2)) (1-(0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0init,val_start,val_flat,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0odeLL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (0) ((12/25*(2/3*x))) (flat (Tile.quota ((y)-1) (0)*(r)) ((12/25*(2/3*x))) (3/2)) (df (Tile.quota ((y)-1) (0)*(r)) ((12/25*(2/3*x))) (3/2)) (1-((12/25*(2/3*x)))) (-1) := by
  apply Polys.closed Calc.S0odeLL_ok (F:=fun r y x => energy (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (0) ((12/25*(2/3*x))) (flat (Tile.quota ((y)-1) (0)*(r)) ((12/25*(2/3*x))) (3/2)) (df (Tile.quota ((y)-1) (0)*(r)) ((12/25*(2/3*x))) (3/2)) (1-((12/25*(2/3*x)))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0odeLL,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0odeLRL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (((3/4*y))-1) (0)*(r)) (((3/4*y))-1) (0) ((12/25*(2/3+1/3*x))) (flat (Tile.quota (((3/4*y))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (df (Tile.quota (((3/4*y))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (1-((12/25*(2/3+1/3*x)))) (-1) := by
  apply Polys.closed Calc.S0odeLRL_ok (F:=fun r y x => energy (Tile.quota (((3/4*y))-1) (0)*(r)) (((3/4*y))-1) (0) ((12/25*(2/3+1/3*x))) (flat (Tile.quota (((3/4*y))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (df (Tile.quota (((3/4*y))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (1-((12/25*(2/3+1/3*x)))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0odeLRL,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0odeLRRL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (((3/4+1/4*(3/4*y)))-1) (0)*(r)) (((3/4+1/4*(3/4*y)))-1) (0) ((12/25*(2/3+1/3*x))) (flat (Tile.quota (((3/4+1/4*(3/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (df (Tile.quota (((3/4+1/4*(3/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (1-((12/25*(2/3+1/3*x)))) (-1) := by
  apply Polys.closed Calc.S0odeLRRL_ok (F:=fun r y x => energy (Tile.quota (((3/4+1/4*(3/4*y)))-1) (0)*(r)) (((3/4+1/4*(3/4*y)))-1) (0) ((12/25*(2/3+1/3*x))) (flat (Tile.quota (((3/4+1/4*(3/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (df (Tile.quota (((3/4+1/4*(3/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (1-((12/25*(2/3+1/3*x)))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0odeLRRL,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0odeLRRRL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) (((3/4+1/4*(3/4+1/4*y)))-1) (0) ((12/25*(2/3+1/3*(1/2*x)))) (flat (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*(1/2*x)))) (3/2)) (df (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*(1/2*x)))) (3/2)) (1-((12/25*(2/3+1/3*(1/2*x))))) (-1) := by
  apply Polys.closed Calc.S0odeLRRRL_ok (F:=fun r y x => energy (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) (((3/4+1/4*(3/4+1/4*y)))-1) (0) ((12/25*(2/3+1/3*(1/2*x)))) (flat (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*(1/2*x)))) (3/2)) (df (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*(1/2*x)))) (3/2)) (1-((12/25*(2/3+1/3*(1/2*x))))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0odeLRRRL,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0odeLRRRR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) (((3/4+1/4*(3/4+1/4*y)))-1) (0) ((12/25*(2/3+1/3*(1/2+1/2*x)))) (flat (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*(1/2+1/2*x)))) (3/2)) (df (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*(1/2+1/2*x)))) (3/2)) (1-((12/25*(2/3+1/3*(1/2+1/2*x))))) (-1) := by
  apply Polys.closed Calc.S0odeLRRRR_ok (F:=fun r y x => energy (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) (((3/4+1/4*(3/4+1/4*y)))-1) (0) ((12/25*(2/3+1/3*(1/2+1/2*x)))) (flat (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*(1/2+1/2*x)))) (3/2)) (df (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*(1/2+1/2*x)))) (3/2)) (1-((12/25*(2/3+1/3*(1/2+1/2*x))))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0odeLRRRR,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0odeLRRR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) (((3/4+1/4*(3/4+1/4*y)))-1) (0) ((12/25*(2/3+1/3*x))) (flat (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (df (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (1-((12/25*(2/3+1/3*x)))) (-1) := by
  exact Tile.span (f:=fun x => energy (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) (((3/4+1/4*(3/4+1/4*y)))-1) (0) ((12/25*(2/3+1/3*x))) (flat (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (df (Tile.quota (((3/4+1/4*(3/4+1/4*y)))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (1-((12/25*(2/3+1/3*x)))) (-1)) (h:=1/2) (r:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testS0odeLRRRL hr hy hz) (fun _ hz => testS0odeLRRRR hr hy hz) hx

lemma testS0odeLRR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (((3/4+1/4*y))-1) (0)*(r)) (((3/4+1/4*y))-1) (0) ((12/25*(2/3+1/3*x))) (flat (Tile.quota (((3/4+1/4*y))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (df (Tile.quota (((3/4+1/4*y))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (1-((12/25*(2/3+1/3*x)))) (-1) := by
  exact Tile.span (f:=fun y => energy (Tile.quota (((3/4+1/4*y))-1) (0)*(r)) (((3/4+1/4*y))-1) (0) ((12/25*(2/3+1/3*x))) (flat (Tile.quota (((3/4+1/4*y))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (df (Tile.quota (((3/4+1/4*y))-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (1-((12/25*(2/3+1/3*x)))) (-1)) (h:=3/4) (r:=1/4)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testS0odeLRRL hr hz hx) (fun _ hz => testS0odeLRRR hr hz hx) hy

lemma testS0odeLR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (0) ((12/25*(2/3+1/3*x))) (flat (Tile.quota ((y)-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (df (Tile.quota ((y)-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (1-((12/25*(2/3+1/3*x)))) (-1) := by
  exact Tile.span (f:=fun y => energy (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (0) ((12/25*(2/3+1/3*x))) (flat (Tile.quota ((y)-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (df (Tile.quota ((y)-1) (0)*(r)) ((12/25*(2/3+1/3*x))) (3/2)) (1-((12/25*(2/3+1/3*x)))) (-1)) (h:=3/4) (r:=1/4)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testS0odeLRL hr hz hx) (fun _ hz => testS0odeLRR hr hz hx) hy

lemma testS0odeL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (0) ((12/25*x)) (flat (Tile.quota ((y)-1) (0)*(r)) ((12/25*x)) (3/2)) (df (Tile.quota ((y)-1) (0)*(r)) ((12/25*x)) (3/2)) (1-((12/25*x))) (-1) := by
  exact Tile.span (f:=fun x => energy (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (0) ((12/25*x)) (flat (Tile.quota ((y)-1) (0)*(r)) ((12/25*x)) (3/2)) (df (Tile.quota ((y)-1) (0)*(r)) ((12/25*x)) (3/2)) (1-((12/25*x))) (-1)) (h:=2/3) (r:=1/3)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testS0odeLL hr hy hz) (fun _ hz => testS0odeLR hr hy hz) hx

lemma testS0odeRL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (((1/2*y))-1) (0)*(r)) (((1/2*y))-1) (0) ((12/25+13/25*x)) (flat (Tile.quota (((1/2*y))-1) (0)*(r)) ((12/25+13/25*x)) (3/2)) (df (Tile.quota (((1/2*y))-1) (0)*(r)) ((12/25+13/25*x)) (3/2)) (1-((12/25+13/25*x))) (-1) := by
  apply Polys.closed Calc.S0odeRL_ok (F:=fun r y x => energy (Tile.quota (((1/2*y))-1) (0)*(r)) (((1/2*y))-1) (0) ((12/25+13/25*x)) (flat (Tile.quota (((1/2*y))-1) (0)*(r)) ((12/25+13/25*x)) (3/2)) (df (Tile.quota (((1/2*y))-1) (0)*(r)) ((12/25+13/25*x)) (3/2)) (1-((12/25+13/25*x))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0odeRL,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0odeRRLL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (((1/2+1/2*(1/2*y)))-1) (0)*(r)) (((1/2+1/2*(1/2*y)))-1) (0) ((12/25+13/25*(1/2*x))) (flat (Tile.quota (((1/2+1/2*(1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*x))) (3/2)) (df (Tile.quota (((1/2+1/2*(1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*x))) (3/2)) (1-((12/25+13/25*(1/2*x)))) (-1) := by
  apply Polys.closed Calc.S0odeRRLL_ok (F:=fun r y x => energy (Tile.quota (((1/2+1/2*(1/2*y)))-1) (0)*(r)) (((1/2+1/2*(1/2*y)))-1) (0) ((12/25+13/25*(1/2*x))) (flat (Tile.quota (((1/2+1/2*(1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*x))) (3/2)) (df (Tile.quota (((1/2+1/2*(1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*x))) (3/2)) (1-((12/25+13/25*(1/2*x)))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0odeRRLL,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0odeRRLRL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) (((1/2+1/2*(1/2+1/2*y)))-1) (0) ((12/25+13/25*(1/2*(1/2*x)))) (flat (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*(1/2*x)))) (3/2)) (df (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*(1/2*x)))) (3/2)) (1-((12/25+13/25*(1/2*(1/2*x))))) (-1) := by
  apply Polys.closed Calc.S0odeRRLRL_ok (F:=fun r y x => energy (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) (((1/2+1/2*(1/2+1/2*y)))-1) (0) ((12/25+13/25*(1/2*(1/2*x)))) (flat (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*(1/2*x)))) (3/2)) (df (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*(1/2*x)))) (3/2)) (1-((12/25+13/25*(1/2*(1/2*x))))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0odeRRLRL,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0odeRRLRR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) (((1/2+1/2*(1/2+1/2*y)))-1) (0) ((12/25+13/25*(1/2*(1/2+1/2*x)))) (flat (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*(1/2+1/2*x)))) (3/2)) (df (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*(1/2+1/2*x)))) (3/2)) (1-((12/25+13/25*(1/2*(1/2+1/2*x))))) (-1) := by
  apply Polys.closed Calc.S0odeRRLRR_ok (F:=fun r y x => energy (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) (((1/2+1/2*(1/2+1/2*y)))-1) (0) ((12/25+13/25*(1/2*(1/2+1/2*x)))) (flat (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*(1/2+1/2*x)))) (3/2)) (df (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*(1/2+1/2*x)))) (3/2)) (1-((12/25+13/25*(1/2*(1/2+1/2*x))))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0odeRRLRR,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0odeRRLR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) (((1/2+1/2*(1/2+1/2*y)))-1) (0) ((12/25+13/25*(1/2*x))) (flat (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*x))) (3/2)) (df (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*x))) (3/2)) (1-((12/25+13/25*(1/2*x)))) (-1) := by
  exact Tile.span (f:=fun x => energy (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) (((1/2+1/2*(1/2+1/2*y)))-1) (0) ((12/25+13/25*(1/2*x))) (flat (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*x))) (3/2)) (df (Tile.quota (((1/2+1/2*(1/2+1/2*y)))-1) (0)*(r)) ((12/25+13/25*(1/2*x))) (3/2)) (1-((12/25+13/25*(1/2*x)))) (-1)) (h:=1/2) (r:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testS0odeRRLRL hr hy hz) (fun _ hz => testS0odeRRLRR hr hy hz) hx

lemma testS0odeRRL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) (((1/2+1/2*y))-1) (0) ((12/25+13/25*(1/2*x))) (flat (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) ((12/25+13/25*(1/2*x))) (3/2)) (df (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) ((12/25+13/25*(1/2*x))) (3/2)) (1-((12/25+13/25*(1/2*x)))) (-1) := by
  exact Tile.span (f:=fun y => energy (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) (((1/2+1/2*y))-1) (0) ((12/25+13/25*(1/2*x))) (flat (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) ((12/25+13/25*(1/2*x))) (3/2)) (df (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) ((12/25+13/25*(1/2*x))) (3/2)) (1-((12/25+13/25*(1/2*x)))) (-1)) (h:=1/2) (r:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testS0odeRRLL hr hz hx) (fun _ hz => testS0odeRRLR hr hz hx) hy

lemma testS0odeRRR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) (((1/2+1/2*y))-1) (0) ((12/25+13/25*(1/2+1/2*x))) (flat (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) ((12/25+13/25*(1/2+1/2*x))) (3/2)) (df (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) ((12/25+13/25*(1/2+1/2*x))) (3/2)) (1-((12/25+13/25*(1/2+1/2*x)))) (-1) := by
  apply Polys.closed Calc.S0odeRRR_ok (F:=fun r y x => energy (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) (((1/2+1/2*y))-1) (0) ((12/25+13/25*(1/2+1/2*x))) (flat (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) ((12/25+13/25*(1/2+1/2*x))) (3/2)) (df (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) ((12/25+13/25*(1/2+1/2*x))) (3/2)) (1-((12/25+13/25*(1/2+1/2*x)))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0odeRRR,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS0odeRR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) (((1/2+1/2*y))-1) (0) ((12/25+13/25*x)) (flat (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) ((12/25+13/25*x)) (3/2)) (df (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) ((12/25+13/25*x)) (3/2)) (1-((12/25+13/25*x))) (-1) := by
  exact Tile.span (f:=fun x => energy (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) (((1/2+1/2*y))-1) (0) ((12/25+13/25*x)) (flat (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) ((12/25+13/25*x)) (3/2)) (df (Tile.quota (((1/2+1/2*y))-1) (0)*(r)) ((12/25+13/25*x)) (3/2)) (1-((12/25+13/25*x))) (-1)) (h:=1/2) (r:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testS0odeRRL hr hy hz) (fun _ hz => testS0odeRRR hr hy hz) hx

lemma testS0odeR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (0) ((12/25+13/25*x)) (flat (Tile.quota ((y)-1) (0)*(r)) ((12/25+13/25*x)) (3/2)) (df (Tile.quota ((y)-1) (0)*(r)) ((12/25+13/25*x)) (3/2)) (1-((12/25+13/25*x))) (-1) := by
  exact Tile.span (f:=fun y => energy (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (0) ((12/25+13/25*x)) (flat (Tile.quota ((y)-1) (0)*(r)) ((12/25+13/25*x)) (3/2)) (df (Tile.quota ((y)-1) (0)*(r)) ((12/25+13/25*x)) (3/2)) (1-((12/25+13/25*x))) (-1)) (h:=1/2) (r:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testS0odeRL hr hz hx) (fun _ hz => testS0odeRR hr hz hx) hy

lemma testS0ode (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (0) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (df (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (-1) := by
  exact Tile.span (f:=fun x => energy (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (0) (x) (flat (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (df (Tile.quota ((y)-1) (0)*(r)) (x) (3/2)) (1-(x)) (-1)) (h:=12/25) (r:=13/25)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testS0odeL hr hy hz) (fun _ hz => testS0odeR hr hy hz) hx

lemma testS0disc (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ guard (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (3/2) := by
  apply Polys.closed Calc.S0disc_ok (F:=fun r y x => guard (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (x) (3/2)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S0disc,val_guard,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma boxS0 (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    Line (Tile.quota ((y)-1) (0)*(r)) ((y)-1) (0) (x) (3/2) :=
  ⟨testS0LLA hr hy hx,
    testS0LRA hr hy hx,
    testS0RRA hr hy hx,
    testS0LLB hr hy hx,
    testS0LRB hr hy hx,
    testS0RRB hr hy hx,
    testS0LLC hr hy hx,
    testS0LRC hr hy hx,
    testS0RRC hr hy hx,
    testS0num hr hy hx,
    testS0init hr hy hx,
    testS0ode hr hy hx,
    testS0disc hr hy hx⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Reed

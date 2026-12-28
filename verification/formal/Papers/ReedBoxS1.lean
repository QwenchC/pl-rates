import Papers.ReedBitsS1
import Papers.ReedChecks
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
variable {r y x : ℝ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

lemma testS1LLA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S1LLA_ok (F:=fun r y x => LL (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S1LLA,val_flat,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS1LRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S1LRA_ok (F:=fun r y x => LR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S1LRA,val_flat,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS1RRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S1RRA_ok (F:=fun r y x => RR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S1RRA,val_flat,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS1LLB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LL (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (1/2*((Tile.quota (1/16*(y)) ((1/16*(y)))*(r))+1)) 0-LL (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) 1 0-LL (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S1LLB_ok (F:=fun r y x => 4*LL (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (1/2*((Tile.quota (1/16*(y)) ((1/16*(y)))*(r))+1)) 0-LL (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) 1 0-LL (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S1LLB,val_flat,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS1LRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (1/2*((Tile.quota (1/16*(y)) ((1/16*(y)))*(r))+1)) 0-LR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) 1 0-LR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S1LRB_ok (F:=fun r y x => 4*LR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (1/2*((Tile.quota (1/16*(y)) ((1/16*(y)))*(r))+1)) 0-LR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) 1 0-LR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S1LRB,val_flat,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS1RRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*RR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (1/2*((Tile.quota (1/16*(y)) ((1/16*(y)))*(r))+1)) 0-RR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) 1 0-RR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S1RRB_ok (F:=fun r y x => 4*RR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (1/2*((Tile.quota (1/16*(y)) ((1/16*(y)))*(r))+1)) 0-RR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) 1 0-RR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S1RRB,val_flat,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS1LLC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) 1 0 := by
  apply Polys.closed Calc.S1LLC_ok (F:=fun r y x => LL (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S1LLC,val_flat,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS1LRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) 1 0 := by
  apply Polys.closed Calc.S1LRC_ok (F:=fun r y x => LR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S1LRC,val_flat,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS1RRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) 1 0 := by
  apply Polys.closed Calc.S1RRC_ok (F:=fun r y x => RR (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S1RRC,val_flat,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS1num (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ (1-(x)) := by
  apply Polys.closed Calc.S1num_ok (F:=fun r y x => (1-(x))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S1num,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS1init (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ start (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (0) (3/2)) (1-(0)) := by
  apply Polys.closed Calc.S1init_ok (F:=fun r y x => start (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (0) (3/2)) (1-(0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S1init,val_start,val_flat,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS1odeL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) ((1/16*(y))) ((12/25*x)) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25*x)) (3/2)) (df (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25*x)) (3/2)) (1-((12/25*x))) (-1) := by
  apply Polys.closed Calc.S1odeL_ok (F:=fun r y x => energy (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) ((1/16*(y))) ((12/25*x)) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25*x)) (3/2)) (df (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25*x)) (3/2)) (1-((12/25*x))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S1odeL,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS1odeRL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) ((1/16*(y))) ((12/25+13/25*(1/3*x))) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25+13/25*(1/3*x))) (3/2)) (df (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25+13/25*(1/3*x))) (3/2)) (1-((12/25+13/25*(1/3*x)))) (-1) := by
  apply Polys.closed Calc.S1odeRL_ok (F:=fun r y x => energy (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) ((1/16*(y))) ((12/25+13/25*(1/3*x))) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25+13/25*(1/3*x))) (3/2)) (df (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25+13/25*(1/3*x))) (3/2)) (1-((12/25+13/25*(1/3*x)))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S1odeRL,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS1odeRR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) ((1/16*(y))) ((12/25+13/25*(1/3+2/3*x))) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25+13/25*(1/3+2/3*x))) (3/2)) (df (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25+13/25*(1/3+2/3*x))) (3/2)) (1-((12/25+13/25*(1/3+2/3*x)))) (-1) := by
  apply Polys.closed Calc.S1odeRR_ok (F:=fun r y x => energy (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) ((1/16*(y))) ((12/25+13/25*(1/3+2/3*x))) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25+13/25*(1/3+2/3*x))) (3/2)) (df (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25+13/25*(1/3+2/3*x))) (3/2)) (1-((12/25+13/25*(1/3+2/3*x)))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S1odeRR,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS1odeR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) ((1/16*(y))) ((12/25+13/25*x)) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25+13/25*x)) (3/2)) (df (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25+13/25*x)) (3/2)) (1-((12/25+13/25*x))) (-1) := by
  exact Tile.span (f:=fun x => energy (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) ((1/16*(y))) ((12/25+13/25*x)) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25+13/25*x)) (3/2)) (df (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) ((12/25+13/25*x)) (3/2)) (1-((12/25+13/25*x))) (-1)) (h:=1/3) (r:=2/3)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testS1odeRL hr hy hz) (fun _ hz => testS1odeRR hr hy hz) hx

lemma testS1ode (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) ((1/16*(y))) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (df (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (-1) := by
  exact Tile.span (f:=fun x => energy (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) ((1/16*(y))) (x) (flat (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (df (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (x) (3/2)) (1-(x)) (-1)) (h:=12/25) (r:=13/25)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testS1odeL hr hy hz) (fun _ hz => testS1odeR hr hy hz) hx

lemma testS1disc (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ guard (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (3/2) := by
  apply Polys.closed Calc.S1disc_ok (F:=fun r y x => guard (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) (x) (3/2)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S1disc,val_guard,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma boxS1 (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    Line (Tile.quota (1/16*(y)) ((1/16*(y)))*(r)) (1/16*(y)) ((1/16*(y))) (x) (3/2) :=
  ⟨testS1LLA hr hy hx,
    testS1LRA hr hy hx,
    testS1RRA hr hy hx,
    testS1LLB hr hy hx,
    testS1LRB hr hy hx,
    testS1RRB hr hy hx,
    testS1LLC hr hy hx,
    testS1LRC hr hy hx,
    testS1RRC hr hy hx,
    testS1num hr hy hx,
    testS1init hr hy hx,
    testS1ode hr hy hx,
    testS1disc hr hy hx⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Reed

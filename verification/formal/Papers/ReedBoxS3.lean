import Papers.ReedBitsS3
import Papers.ReedChecks
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
variable {r y x : ℝ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

lemma testS3LLA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S3LLA_ok (F:=fun r y x => LL (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S3LLA,val_flat,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS3LRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S3LRA_ok (F:=fun r y x => LR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S3LRA,val_flat,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS3RRA (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S3RRA_ok (F:=fun r y x => RR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S3RRA,val_flat,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS3LLB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LL (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (1/2*((Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r))+1)) 0-LL (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) 1 0-LL (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S3LLB_ok (F:=fun r y x => 4*LL (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (1/2*((Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r))+1)) 0-LL (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) 1 0-LL (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S3LLB,val_flat,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS3LRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*LR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (1/2*((Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r))+1)) 0-LR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) 1 0-LR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S3LRB_ok (F:=fun r y x => 4*LR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (1/2*((Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r))+1)) 0-LR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) 1 0-LR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S3LRB,val_flat,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS3RRB (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ 4*RR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (1/2*((Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r))+1)) 0-RR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) 1 0-RR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) 0 := by
  apply Polys.closed Calc.S3RRB_ok (F:=fun r y x => 4*RR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (1/2*((Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r))+1)) 0-RR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) 1 0-RR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S3RRB,val_flat,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS3LLC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LL (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) 1 0 := by
  apply Polys.closed Calc.S3LLC_ok (F:=fun r y x => LL (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S3LLC,val_flat,val_LL,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS3LRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ LR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) 1 0 := by
  apply Polys.closed Calc.S3LRC_ok (F:=fun r y x => LR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S3LRC,val_flat,val_LR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS3RRC (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ RR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) 1 0 := by
  apply Polys.closed Calc.S3RRC_ok (F:=fun r y x => RR (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) 1 0) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S3RRC,val_flat,val_RR,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS3num (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ (1-(x)) := by
  apply Polys.closed Calc.S3num_ok (F:=fun r y x => (1-(x))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S3num,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS3init (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ start (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (0) (1/2)) (1-(0)) := by
  apply Polys.closed Calc.S3init_ok (F:=fun r y x => start (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (0) (1/2)) (1-(0))) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S3init,val_start,val_flat,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS3odeL (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) ((1/4+1/2*(y))) ((1/2*x)) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) ((1/2*x)) (1/2)) (df (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) ((1/2*x)) (1/2)) (1-((1/2*x))) (-1) := by
  apply Polys.closed Calc.S3odeL_ok (F:=fun r y x => energy (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) ((1/4+1/2*(y))) ((1/2*x)) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) ((1/2*x)) (1/2)) (df (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) ((1/2*x)) (1/2)) (1-((1/2*x))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S3odeL,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS3odeR (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) ((1/4+1/2*(y))) ((1/2+1/2*x)) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) ((1/2+1/2*x)) (1/2)) (df (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) ((1/2+1/2*x)) (1/2)) (1-((1/2+1/2*x))) (-1) := by
  apply Polys.closed Calc.S3odeR_ok (F:=fun r y x => energy (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) ((1/4+1/2*(y))) ((1/2+1/2*x)) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) ((1/2+1/2*x)) (1/2)) (df (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) ((1/2+1/2*x)) (1/2)) (1-((1/2+1/2*x))) (-1)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S3odeR,val_df,val_flat,val_energy,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testS3ode (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ energy (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) ((1/4+1/2*(y))) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (df (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (-1) := by
  exact Tile.span (f:=fun x => energy (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) ((1/4+1/2*(y))) (x) (flat (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (df (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (x) (1/2)) (1-(x)) (-1)) (h:=1/2) (r:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hz => testS3odeL hr hy hz) (fun _ hz => testS3odeR hr hy hz) hx

lemma testS3disc (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    0≤ guard (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (1/2) := by
  apply Polys.closed Calc.S3disc_ok (F:=fun r y x => guard (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) (x) (1/2)) _ hr hy hx
  · fun_prop
  intro r y x
  norm_num [Calc.S3disc,val_guard,Tile.val_quota,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma boxS3 (hr : r∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    Line (Tile.quota (1/4+1/2*(y)) ((1/4+1/2*(y)))*(r)) (1/4+1/2*(y)) ((1/4+1/2*(y))) (x) (1/2) :=
  ⟨testS3LLA hr hy hx,
    testS3LRA hr hy hx,
    testS3RRA hr hy hx,
    testS3LLB hr hy hx,
    testS3LRB hr hy hx,
    testS3RRB hr hy hx,
    testS3LLC hr hy hx,
    testS3LRC hr hy hx,
    testS3RRC hr hy hx,
    testS3num hr hy hx,
    testS3init hr hy hx,
    testS3ode hr hy hx,
    testS3disc hr hy hx⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Reed

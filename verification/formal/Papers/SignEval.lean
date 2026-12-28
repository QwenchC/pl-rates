import Papers.SignPlots
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Polys
open BoxProof Plot
lemma eval_K (q y : Plot) (p : Point) :
    (Check.K q y).val p=K (q.val p) (y.val p) := by
  norm_num [Check.K,K,Plot.plus,Plot.minus,Plot.times,Plot.numeral]

lemma eval_W (q y : Plot) (p : Point) :
    (Check.W q y).val p=W (q.val p) (y.val p) := by
  norm_num [Check.W,W,Plot.minus,Plot.times,Plot.numeral]

lemma eval_N (q y t u : Plot) (p : Point) :
    (Check.N q y t u).val p=N (q.val p) (y.val p) (t.val p) (u.val p) := by
  norm_num [Check.N,N,Plot.minus,Plot.times]

lemma eval_slope (q y m : Plot) (p : Point) :
    (Check.slope q y m).val p=slope (q.val p) (y.val p) (m.val p) := by
  norm_num [Check.slope,slope,Plot.plus,Plot.minus,Plot.times,Plot.numeral]

lemma eval_C (q y t u : Plot) (p : Point) :
    (Check.C q y t u).val p=C (q.val p) (y.val p) (t.val p) (u.val p) := by
  norm_num [Check.C,C,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,eval_K,eval_W,eval_N]

lemma eval_J (q y t u m : Plot) (p : Point) :
    (Check.J q y t u m).val p=J (q.val p) (y.val p) (t.val p) (u.val p) (m.val p) := by
  norm_num [Check.J,J,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,eval_K,eval_W,eval_N,eval_slope,eval_C]

lemma eval_H (q y t u m : Plot) (p : Point) :
    (Check.H q y t u m).val p=H (q.val p) (y.val p) (t.val p) (u.val p) (m.val p) := by
  norm_num [Check.H,H,Plot.plus,Plot.times,Plot.pow,Plot.numeral,eval_K,eval_W,eval_slope,eval_J]

lemma eval_base (q y m : Plot) (p : Point) :
    (Check.base q y m).val p=base (q.val p) (y.val p) (m.val p) := by
  norm_num [Check.base,base,Plot.minus,Plot.times,Plot.numeral,eval_K]

lemma eval_ratio (q y t u : Plot) (p : Point) :
    (Check.ratio q y t u).val p=ratio (q.val p) (y.val p) (t.val p) (u.val p) := by
  norm_num [Check.ratio,ratio,Plot.plus,Plot.minus,Plot.times,Plot.numeral,eval_K,eval_base]

lemma eval_edge (q y t u : Plot) (p : Point) :
    (Check.edge q y t u).val p=edge (q.val p) (y.val p) (t.val p) (u.val p) := by
  norm_num [Check.edge,edge,Plot.minus,Plot.times,Plot.pow,Plot.numeral,eval_K,eval_W,eval_N,eval_H,eval_base]

lemma eval_tip (q y t u : Plot) (p : Point) :
    (Check.tip q y t u).val p=tip (q.val p) (y.val p) (t.val p) (u.val p) := by
  norm_num [Check.tip,tip,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,eval_K,eval_W,eval_N,eval_H,eval_ratio]

lemma eval_back (q y k b : Plot) (p : Point) :
    (Check.back q y k b).val p=back (q.val p) (y.val p) (k.val p) (b.val p) := by
  norm_num [Check.back,back,Plot.plus,Plot.minus,Plot.times,Plot.numeral]

end PL01.Family.PG.Polys

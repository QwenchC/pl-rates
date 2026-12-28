import Papers.BankEval
import Papers.BankBitsG
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {x r z : ℝ}

lemma testGL (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let q := 7/8+1/8*x
    let y := 2*z-1
    0 ≤ signL q (1-2*r*(1-q)) y (0) (1)
      (polG ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^5) := by
  apply Polys.closed Calc.okGL (F:=fun x r z =>
    let q := 7/8+1/8*x
    let y := 2*z-1
    signL q (1-2*r*(1-q)) y (0) (1)
      (polG ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^5)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.boxGL,eval_signL,eval_polG,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testGH (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let q := 7/8+1/8*x
    let y := 2*z-1
    0 ≤ signH q (1-2*r*(1-q)) y (0) (1)
      (polG ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^5) := by
  apply Polys.closed Calc.okGH (F:=fun x r z =>
    let q := 7/8+1/8*x
    let y := 2*z-1
    signH q (1-2*r*(1-q)) y (0) (1)
      (polG ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^5)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.boxGH,eval_signH,eval_polG,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

end PL01.Family.PG.Transfer.Seed.Bank.Cert

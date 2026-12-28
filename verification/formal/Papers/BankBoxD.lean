import Papers.BankEval
import Papers.BankBitsD
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {x r z : ℝ}

lemma testDL (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let q := 3/4+1/8*x
    let y := 2*z-1
    0 ≤ signL q (1-1/4*r) y (0) (1)
      (polD x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^5) := by
  apply Polys.closed Calc.okDL (F:=fun x r z =>
    let q := 3/4+1/8*x
    let y := 2*z-1
    signL q (1-1/4*r) y (0) (1)
      (polD x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^5)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.boxDL,eval_signL,eval_polD,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testDH (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let q := 3/4+1/8*x
    let y := 2*z-1
    0 ≤ signH q (1-1/4*r) y (0) (1)
      (polD x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^5) := by
  apply Polys.closed Calc.okDH (F:=fun x r z =>
    let q := 3/4+1/8*x
    let y := 2*z-1
    signH q (1-1/4*r) y (0) (1)
      (polD x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^5)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.boxDH,eval_signH,eval_polD,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

end PL01.Family.PG.Transfer.Seed.Bank.Cert

import Papers.BankEval
import Papers.BankBitsH
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {x r z : ℝ}

lemma testHL (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let q := 7/8+1/8*x
    let y := 2*z-1
    0 ≤ signL q (1-2*r*(1-q)) y (1/2) (1)
      (polH ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^2) := by
  apply Polys.closed Calc.okHL (F:=fun x r z =>
    let q := 7/8+1/8*x
    let y := 2*z-1
    signL q (1-2*r*(1-q)) y (1/2) (1)
      (polH ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^2)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.boxHL,eval_signL,eval_polH,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testHH (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let q := 7/8+1/8*x
    let y := 2*z-1
    0 ≤ signH q (1-2*r*(1-q)) y (1/2) (1)
      (polH ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^2) := by
  apply Polys.closed Calc.okHH (F:=fun x r z =>
    let q := 7/8+1/8*x
    let y := 2*z-1
    signH q (1-2*r*(1-q)) y (1/2) (1)
      (polH ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^2)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.boxHH,eval_signH,eval_polH,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

end PL01.Family.PG.Transfer.Seed.Bank.Cert

import Papers.BankEval
import Papers.BankBitsA
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {x r z : ℝ}

lemma testAL (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let q := 5/8*x
    let y := 2*z-1
    0 ≤ signL q (1-1/4*r) y (3-4*q) (1)
      (polA x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^9) := by
  apply Polys.closed Calc.okAL (F:=fun x r z =>
    let q := 5/8*x
    let y := 2*z-1
    signL q (1-1/4*r) y (3-4*q) (1)
      (polA x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^9)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.boxAL,eval_signL,eval_polA,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testAH (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let q := 5/8*x
    let y := 2*z-1
    0 ≤ signH q (1-1/4*r) y (3-4*q) (1)
      (polA x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^9) := by
  apply Polys.closed Calc.okAH (F:=fun x r z =>
    let q := 5/8*x
    let y := 2*z-1
    signH q (1-1/4*r) y (3-4*q) (1)
      (polA x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^9)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.boxAH,eval_signH,eval_polA,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

end PL01.Family.PG.Transfer.Seed.Bank.Cert

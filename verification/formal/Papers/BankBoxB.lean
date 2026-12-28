import Papers.BankEval
import Papers.BankBitsB
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {x r z : ℝ}

lemma testBL (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let q := 5/8+1/8*x
    let y := 2*z-1
    0 ≤ signL q (1-1/4*r) y (3-4*q) (1)
      (polB x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^3) := by
  apply Polys.closed Calc.okBL (F:=fun x r z =>
    let q := 5/8+1/8*x
    let y := 2*z-1
    signL q (1-1/4*r) y (3-4*q) (1)
      (polB x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^3)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.boxBL,eval_signL,eval_polB,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

lemma testBH (hx : x∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let q := 5/8+1/8*x
    let y := 2*z-1
    0 ≤ signH q (1-1/4*r) y (3-4*q) (1)
      (polB x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^3) := by
  apply Polys.closed Calc.okBH (F:=fun x r z =>
    let q := 5/8+1/8*x
    let y := 2*z-1
    signH q (1-1/4*r) y (3-4*q) (1)
      (polB x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^3)) _ hx hr hz
  · fun_prop
  intro x r z
  norm_num [Calc.boxBH,eval_signH,eval_polB,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

end PL01.Family.PG.Transfer.Seed.Bank.Cert

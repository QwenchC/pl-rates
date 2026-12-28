import Papers.BankPlots
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
namespace Calc
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

def boxSL :=
  let q := (frac 3 4)*Plot.X
  let y := 2*Plot.Z-1
  signL q (1-(frac 1 4)*Plot.Y) y (0) ((frac 41 32)*q)
    (polS ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^2)

lemma okSL : boxSL.OK radix := by decide +kernel

def boxSH :=
  let q := (frac 3 4)*Plot.X
  let y := 2*Plot.Z-1
  signH q (1-(frac 1 4)*Plot.Y) y (0) ((frac 41 32)*q)
    (polS ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^2)

lemma okSH : boxSH.OK radix := by decide +kernel
end Calc
end PL01.Family.PG.Transfer.Seed.Bank.Cert

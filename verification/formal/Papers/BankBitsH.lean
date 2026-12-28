import Papers.BankPlots
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
namespace Calc
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

def boxHL :=
  let q := (frac 7 8)+(frac 1 8)*Plot.X
  let y := 2*Plot.Z-1
  signL q (1-2*Plot.Y*(1-q)) y ((frac 1 2)) (1)
    (polH ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^2)

lemma okHL : boxHL.OK radix := by decide +kernel

def boxHH :=
  let q := (frac 7 8)+(frac 1 8)*Plot.X
  let y := 2*Plot.Z-1
  signH q (1-2*Plot.Y*(1-q)) y ((frac 1 2)) (1)
    (polH ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^2)

lemma okHH : boxHH.OK radix := by decide +kernel
end Calc
end PL01.Family.PG.Transfer.Seed.Bank.Cert

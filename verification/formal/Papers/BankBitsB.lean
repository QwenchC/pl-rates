import Papers.BankPlots
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
namespace Calc
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

def boxBL :=
  let q := (frac 5 8)+(frac 1 8)*Plot.X
  let y := 2*Plot.Z-1
  signL q (1-(frac 1 4)*Plot.Y) y (3-4*q) (1)
    (polB Plot.X ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^3)

lemma okBL : boxBL.OK radix := by decide +kernel

def boxBH :=
  let q := (frac 5 8)+(frac 1 8)*Plot.X
  let y := 2*Plot.Z-1
  signH q (1-(frac 1 4)*Plot.Y) y (3-4*q) (1)
    (polB Plot.X ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^3)

lemma okBH : boxBH.OK radix := by decide +kernel
end Calc
end PL01.Family.PG.Transfer.Seed.Bank.Cert

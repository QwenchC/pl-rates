import Papers.BerylFold
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ}  {p q : ℚ}

namespace Pipe
def coef : Pipe (ι:=ι) (fun _ => a) := one.half.sqrt
def weight : Pipe (ι:=ι) (fun _ => W) := one.add (two.mul coef)
def mass : Pipe (ι:=ι) (fun _ => M) := two.mul weight
def beta : Pipe (ι:=ι) (fun _ => β) := (one.add coef).half
def y : Pipe (ι:=ι) (fun _ => Y) := mass.sqrt
def four : Pipe (ι:=ι) (fun _ => 4) := (lit 4).cast (fun _ => by norm_num)
def x : Pipe (ι:=ι) (fun _ => X) :=
  (four.add (four.mul coef)).sqrt.cast fun _ => by rw [←Xsq,sqrt_sq xp.le]
def en : Pipe (ι:=ι) (fun _ => Noise.n) := x.sq
def em : Pipe (ι:=ι) (fun _ => Noise.m) := (weight.mul x).mul y
def ell : Pipe (ι:=ι) (fun _ => L) :=
  (((((lit 16).mul weight.sq).mul weight).mul coef).sqrt).cast fun _ => by
    rw [show (↑(16:ℚ):ℝ)*W^2*W*a=L^2 by rw [OracleGame.L_sq];push_cast;ring,sqrt_sq lp.le]
def kappa : Pipe (ι:=ι) (fun _ => κ) :=
  (coef.sub one.half).cast fun _ => by
    rw [κ,eq_div_iff mp.ne',M,W]
    linarith only [aa]
end Pipe

end PL01.Family.Coin.Noise.Compute

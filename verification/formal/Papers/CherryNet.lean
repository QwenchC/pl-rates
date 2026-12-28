import Papers.CherryChange
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ x y u s t : ℝ}
universe e
open Interp
variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {P : E} {r : Profile N} {D H Y : Mat N}

variable {i j n : ℕ} {l : Ix N}
variable {m : Mix N}

variable {b : Bonus N}
def baseline (r : Profile N) (m : Mix N) :=
  endpoint r.δ r.price r.last+residual (prices r.p r.δ r.price r.last) m.orig 0
def net (r : Profile N) (m : Mix N) (b : Bonus N) (x t : ℝ) :=
  t+bonusFee r m b/2-r.δ^2*b.gain r m+allowance N x

structure Authorized (r : Profile N) (m : Mix N) (b : Bonus N)
    (x : ℝ) (D H : Mat N) : Prop where
  frame : r.Good
  branches : m.Valid r
  paid : b.Good r m
  plus : Modest (m.plus r)
  minus : Modest (m.minus r)
  d : Modest D
  h : Modest H
  ε : 0 ≤ x
  cd : Close (m.plus r) D x
  ch : Close (m.minus r) H x

theorem Authorized.total (a : Authorized r m b x D H) (ht : baseline r m ≤ t)
    (hf : ConvexPL (r.δ^2/(1+r.δ^2)) F) (h₀ : F.f 0=1) :
    (loss F D+loss F H)/2 ≤ net r m b x t := by
  have hp := fair a.frame a.branches a.paid a.plus a.minus hf h₀
  have hd := transport a.frame.dp hf h₀ a.ε a.plus a.d a.cd
  have hh := transport a.frame.dp hf h₀ a.ε a.minus a.h a.ch
  unfold net
  unfold baseline at ht
  linarith only [hp,hd,hh,ht,both_fee r m b]

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin

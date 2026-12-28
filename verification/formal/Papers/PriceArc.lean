import Papers.ModeJoin
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

open PL01.Family.PG.Action
namespace Seed
variable (B : Seed p ℓ β L) (T : ℝ → ℝ) (c : ℝ)
/- Density formulas use θ as the independent variable and T = z τ.
The variables in the last three columns of Ledger are supplied by FTC. -/
def rwgt (ℓ t : ℝ) := w t/n ℓ t
def rv (t : ℝ) := rwgt ℓ t*B.F t
def U (t : ℝ) := B.rv t+B.S t*T t
def Ω (p ℓ : ℝ) (T : ℝ → ℝ) (t : ℝ) :=
  w t*deriv T t+p*rwgt ℓ t+3*t*(1-ℓ)*T t/n ℓ t-T t^2
def j (t : ℝ) := (1-t*T t)/(B.v-t*B.S t)
def back (t : ℝ) := (T t-t)/(c-B.S t)
def help (t : ℝ) := Ω p ℓ T t/B.U T t+B.j T t
def out (t : ℝ) := (T t-t+B.S t*B.help T t)/c
def drop (t : ℝ) := B.help T t-B.out T c t
def coin (t : ℝ) := B.rv t/B.U T t
def charge (k t : ℝ) := (B.flow k).K t*B.coin T t
def scaleM (k t : ℝ) := B.flux k t*B.coin T t/w t
def book (k : ℝ) : Ledger :=
  ⟨B.charge T k,fun t => B.scaleM T k t*B.out T c t,
   fun t => B.scaleM T k t*B.j T t,fun t => B.scaleM T k t*B.drop T c t,0,0,0⟩
def good (t : ℝ) :=
  B.U T t*(B.out T c t+B.j T t-(B.flow 1).t t/(1-(B.flow 1).t t)*B.drop T c t)
    ≥ (1-ℓ)*rwgt ℓ t

structure Room (B : Seed p ℓ β L) (T : ℝ → ℝ) (c t : ℝ) : Prop where
  mem : t∈B.arcSet
  pos : 0≤T t
  high : t≤T t
  low : t*T t≤1
  cp : 0<c
  sl : B.S t<c
  angle : t*B.S t<B.v
  smooth : DifferentiableAt ℝ T t
end Seed
end PL01.Family.PG.Transfer

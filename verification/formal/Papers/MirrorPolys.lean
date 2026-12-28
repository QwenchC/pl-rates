import Papers.SignPlots
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ}
namespace Forms
open BoxProof Plot
def mix (g ℓ : ℝ) :=
  let e := 1-ℓ*g^2
  let u := 1-g^2
  315*e^3-(1-g)*(105*e^3-42*ℓ*u*e^2-18*(ℓ*u)^2*e-10*(ℓ*u)^3)
def rate (g ℓ a b : ℝ) :=
  let e := 1-ℓ*g^2
  let u := 1-g^2
  let h := (1-ℓ)*g^2
  let v := 2*h-u*(3*e-u)
  (2*e*v+h^2*u)*b+2*(h*(e+ℓ*g^2*u)-e*v)*a
def first (g ℓ : ℝ) :=
  let e := 1-ℓ*g^2
  let u := 1-g^2
  rate g ℓ (2*u*mix g ℓ) (315*g*e^2*(e+u))
def second (g ℓ : ℝ) :=
  let e := 1-ℓ*g^2
  let u := 1-g^2
  let h := (1-ℓ)*g^2
  rate g ℓ (315*h*g*e^3+2*u*mix g ℓ) (630*g*e^3)

namespace Check
def mix (g ℓ : Plot) :=
  let e := 1-ℓ*g^2
  let u := 1-g^2
  315*e^3-(1-g)*(105*e^3-42*ℓ*u*e^2-18*(ℓ*u)^2*e-10*(ℓ*u)^3)
def rate (g ℓ a b : Plot) :=
  let e := 1-ℓ*g^2
  let u := 1-g^2
  let h := (1-ℓ)*g^2
  let v := 2*h-u*(3*e-u)
  (2*e*v+h^2*u)*b+2*(h*(e+ℓ*g^2*u)-e*v)*a
def first (g ℓ : Plot) :=
  let e := 1-ℓ*g^2
  let u := 1-g^2
  rate g ℓ (2*u*mix g ℓ) (315*g*e^2*(e+u))
def second (g ℓ : Plot) :=
  let e := 1-ℓ*g^2
  let u := 1-g^2
  let h := (1-ℓ)*g^2
  rate g ℓ (315*h*g*e^3+2*u*mix g ℓ) (630*g*e^3)

def radix : Radix := ⟨192,18,8⟩
end Check
end Forms
end PL01.Family.PG.Transfer.Seed.Mirror

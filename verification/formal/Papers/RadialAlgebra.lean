import Papers.TransferEnergy
/-! Polynomial eliminations for the radial derivative. The cancellations
use both the radial equation and the transfer energy identity. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}

namespace Radial
variable {A G J u : ℝ}

def slope (ℓ A J h : ℝ) := 2*((1-ℓ)*J)*h+(2*(1-ℓ)*A-1-ℓ)
def eq (ℓ q A G J h : ℝ) := (1-ℓ)*(J*h^2+2*A*h+q*G)-(1+q+(1+ℓ)*h)
def partialZ (p ℓ q A G J h : ℝ) :=
  (1-ℓ)*(vj p ℓ q A J*h^2+2*va p ℓ q G J*h+q*vg ℓ q A G+vz ℓ q*G)-vz ℓ q
def U (ℓ q A G : ℝ) := G*(1-ℓ*q^2)-2*A*(1-q)
def V0 (p ℓ q A J : ℝ) := 2*p*A*(1-ℓ*q)-J*(1-ℓ*q^2)
def T (p ℓ q G J : ℝ) := p*G*(1-ℓ*q)-J*(1-q)
def pos (p ℓ q A G J h : ℝ) :=
  V0 p ℓ q A J*h^2+2*q*h*T p ℓ q G J+q*U ℓ q A G
def dir (p ℓ q A G J : ℝ) := 2*A*p*(1+q)-p*G*(1+ℓ)*q-J*(1+q^2)
def cost (p ℓ q h : ℝ) :=
  (p-ℓ)*((h+q)^2-(1-p)*(1-ℓ*q)*h^2)+(1-p)*q*(1+ℓ*h)^2

set_option maxHeartbeats 2200000
lemma time_eq (he : eq ℓ q A G J h=0) :
    partialZ p ℓ q A G J h*(1-ℓ*q)-vz ℓ q*(1+ℓ*h)*slope ℓ A J h =
      (1-ℓ)*(1-ℓ*q)*pos p ℓ q A G J h := by
  unfold eq at he
  unfold partialZ slope pos U V0 T va vg vj vz
  linear_combination -2*ℓ*q*(1-q)*(1-ℓ*q)*he

lemma dir_eq (he : eq ℓ q A G J h=0) :
    (va p ℓ q G J+vj p ℓ q A J*h)*slope ℓ A J h-J*partialZ p ℓ q A G J h=
      (1-ℓ*q)*dir p ℓ q A G J := by
  unfold eq at he
  unfold partialZ slope dir va vg vj vz
  linear_combination (2*p*A*(1-ℓ*q)-q*(1-ℓ)*J-(1-q)*(1-ℓ*q)*J)*he

lemma energy_eq (he : residual p ℓ q A G J=0) :
    cost p ℓ q h * dir p ℓ q A G J =
      p*((p-ℓ)-(1-p)*q)*pos p ℓ q A G J h := by
  unfold residual at he
  unfold cost pos dir U V0 T
  linear_combination -q*(h^2*p*(1+ℓ)+2*h*p*(1+q)+1+q^2)*he
end Radial
end PL01.Family.PG.Transfer

import Papers.BranchRoots
/-! Derivatives with common scale z ω ν. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}

def scale (ℓ z : ℝ) := z*w z*n ℓ z
def vz (ℓ q : ℝ) := 2*q*(1-q)*(1-ℓ*q)
def va (p ℓ q G J : ℝ) := q*(p*G*(1-ℓ*q)+J*(1-q))
def vg (ℓ q A G : ℝ) := 2*A*(1-q)+q*(1-ℓ)*G-(1-q)*(1-ℓ*q)*G
def vj (p ℓ q A J : ℝ) := 2*p*A*(1-ℓ*q)-q*(1-ℓ)*J-(1-q)*(1-ℓ*q)*J

namespace Frame
variable (L : Frame p ℓ) (hz : 0<z) (hu : z<1)
include hz hu
include L in
lemma sc : 0<scale ℓ z :=
  mul_pos (mul_pos hz (wpos (regular hz hu))) (npos L.lt (regular hz hu))

include L in
lemma jq : HasDerivAt (fun t : ℝ => t^2) (vz ℓ (z^2)/scale ℓ z) z := by
  have hw := wpos (regular hz hu)
  have hv := npos L.lt (regular hz hu)
  convert! (hasDerivAt_id' z).pow 2 using 1
  rw [scale,show vz ℓ (z^2)=2*z^2*w z*n ℓ z from rfl]
  norm_num
  field_simp

lemma ja : HasDerivAt L.diag (va p ℓ (z^2) (L.G z) (L.J z)/scale ℓ z) z := by
  have hw := wpos (regular hz hu)
  have hv := npos L.lt (regular hz hu)
  convert! L.ddiag (regular hz hu) using 1
  rw [L.top_eq,L.bot_eq,scale,
    show va p ℓ (z^2) (L.G z) (L.J z)=z^2*(p*L.G z*n ℓ z+L.J z*w z) from rfl]
  field_simp

lemma jg : HasDerivAt L.G (vg ℓ (z^2) (L.diag z) (L.G z)/scale ℓ z) z := by
  have hw := wpos (regular hz hu)
  have hv := npos L.lt (regular hz hu)
  convert! L.dG hz hu using 1
  rw [scale,show vg ℓ (z^2) (L.diag z) (L.G z)=
    2*L.diag z*w z+z^2*(1-ℓ)*L.G z-w z*n ℓ z*L.G z from rfl]
  field_simp

lemma jj : HasDerivAt L.J (vj p ℓ (z^2) (L.diag z) (L.J z)/scale ℓ z) z := by
  have hw := wpos (regular hz hu)
  have hv := npos L.lt (regular hz hu)
  convert! L.dJ hz hu using 1
  rw [scale,show vj p ℓ (z^2) (L.diag z) (L.J z)=
    2*p*L.diag z*n ℓ z-z^2*(1-ℓ)*L.J z-w z*n ℓ z*L.J z from rfl]
  field_simp
end Frame
end PL01.Family.PG.Transfer

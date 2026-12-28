import Papers.FlintTune
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}

namespace Tune
variable (R : Tune N L t) (hd : 0<δ) (hl : 0<L)
include R hd hl

omit hl in
lemma reduce_cross (hd₁ : δ≤1) (hx : 0≤x) (hy : 0≤y)
    (h : short t δ*z≤budget L*((x/δ+y)/δ)) : long t δ*z≤x+y := by
  have ht := R.tp
  calc
    long t δ*z = t*δ^2*(short t δ*z) := by unfold long short;ring
    _ ≤ t*δ^2*(budget L*((x/δ+y)/δ)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = t*budget L*(x+δ*y) := by field_simp
    _ ≤ x+δ*y := mul_le_of_le_one_left (by positivity) R.first
    _ ≤ x+y := add_le_add le_rfl (mul_le_of_le_one_left hy hd₁)

lemma reduce_loss (h : x^2≤L^2*y) :
    (L+1)*penalty N L (short t δ) x≤long t δ*δ*y := by
  have ht := R.tp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl)
  calc
    L^2*((L+1)*penalty N L (short t δ) x) =
        t*((L+1)*scale L N^2*L^2)*(long t δ*δ*x^2) := by
          unfold penalty short long;ring
    _ ≤ long t δ*δ*x^2 := mul_le_of_le_one_left (by unfold long; positivity) R.second
    _ ≤ long t δ*δ*(L^2*y) := mul_le_mul_of_nonneg_left h (by unfold long;positivity)
    _ = L^2*(long t δ*δ*y) := by ring

lemma reduce_reward (hx : 1≤x) (h : x^2≤L^2*y) :
    2*reward t L*δ^6≤long t δ*δ*y := by
  have ht := R.tp
  have he : 1≤L^2*y := (one_le_pow₀ hx).trans h
  rw [reward,long]
  field_simp
  linarith only [he]
end Tune

end PL01.Family.Coin.Fixed.Core.Star.Fair

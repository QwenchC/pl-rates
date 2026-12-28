import Papers.FlintAxis
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}
variable {K₀ : Couple N p.val} {T : Tail K₀}
universe u₁
open Interp
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {Z : E}

def spread (K : Couple N p.val) (δ L τ : ℝ) (F : Smooth E) (D H : Mat N) :=
  basis K δ L τ F D H/δ
def force (L : ℝ) := (2+2*L)*factor L

namespace Duo
variable (U : Duo T q δ L β τ F X D H)
include U

lemma spread_nn : 0≤ spread K₀ δ L τ F D H := div_nonneg U.basis_nn U.data.dt.le

lemma loose : basis K₀ δ L τ F D H≤ spread K₀ δ L τ F D H :=
  (le_div_iff₀ U.data.dt).mpr (mul_le_of_le_one_right U.basis_nn U.data.lim)

lemma joint_le : joint K₀ δ F D H≤ spread K₀ δ L τ F D H :=
  le_trans ((le_div_iff₀ U.data.dt).mpr (mul_le_of_le_one_right U.loss_pos U.data.lim))
    ((le_add_of_nonneg_right (penalty_nn N L τ (weight F D p))).trans U.loose)

lemma pen_le : penalty N L τ (weight F D p)≤ spread K₀ δ L τ F D H :=
  (le_add_of_nonneg_left (div_nonneg U.loss_pos U.data.dt.le)).trans U.loose

lemma combined :
    weights K₀ δ p*⟪deltaG F D H p,vectors F H p⟫+
    weights K₀ δ q*⟪deltaG F D H p,vectors F H q⟫≤force L*spread K₀ δ L τ F D H := by
  have hl := U.data.lp
  have hd := U.data.dt
  have hf : 0≤factor L := by unfold factor cost pad; positivity
  have hx := U.split_dot.1.trans (mul_le_mul_of_nonneg_left U.loose hf)
  have hy := U.split_dot.2
  rw [abs_mul,abs_of_pos hd] at hy
  have hz : |dot F D H p H (T.slope δ)|≤factor L*spread K₀ δ L τ F D H := by
    rw [spread,←mul_div_assoc,le_div_iff₀' hd]
    exact hy
  have hp := mul_le_mul U.data.weight_bound hx (abs_nonneg _) (by positivity)
  have hq := mul_le_mul U.data.denom_bound hz (abs_nonneg _) one_pos.le
  have he : dot F D H p H (weights K₀ δ) =
    weights K₀ δ p*⟪deltaG F D H p,vectors F H p⟫+
    weights K₀ δ q*⟪deltaG F D H p,vectors F H q⟫ := by
    rw [dot_eq,U.data.reduce_two]
  rw [←he,U.data.weights_eq,dot_add,force]
  refine (le_abs_self _).trans ((abs_add_le _ _).trans ?_)
  rw [←abs_mul] at hp hq
  linarith only [hp,hq]

end Duo

end PL01.Family.Coin.Fixed.Core.Star.Fair

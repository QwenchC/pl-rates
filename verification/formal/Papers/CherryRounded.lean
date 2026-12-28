import Papers.CherryRound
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

def allowance (N : ℕ) (x : ℝ) := x*5*(radius N)^2

lemma transport_scaled (hd : 0 < δ) (h : Fixed.State F δ) (hx : 0 ≤ x)
    (hD : Modest D) (hH : Modest H) (hu : Close D H x) :
    δ^2*(loss F H-loss F D) ≤ allowance N x := by
  let z := positions F H N
  let w := positions F D N
  have ht := h.law.1 z w
  have hr : F.f z-F.f w ≤ ‖F.g z‖*‖z-w‖ := by
    have hg := (abs_le.mp (abs_real_inner_le_norm (F.g z) (w-z))).1
    rw [norm_sub_rev] at hg
    linarith only [ht,hg]
  have hg : δ*‖F.g z‖ ≤ radius N := by
    have he := grad_bound hd h hH (le_refl N)
    change δ*‖-F.g z‖ ≤ _ at he
    rwa [norm_neg] at he
  have hv : δ*‖z-w‖ ≤ x*(5*radius N) := by
    rw [norm_sub_rev]
    exact separation hd h hx hD hH hu le_rfl
  apply (mul_le_mul_of_nonneg_left hr (sq_nonneg δ)).trans
  rw [sq,mul_mul_mul_comm]
  apply (mul_le_mul hg hv (by positivity) (radius_pos N).le).trans_eq
  unfold allowance
  ring

lemma transport (hd : 0 < δ) (hf : ConvexPL (δ^2/(1+δ^2)) F) (h₀ : F.f 0=1) (hx : 0 ≤ x)
    (hD : Modest D) (hH : Modest H) (hu : Close D H x) :
    loss F H-loss F D ≤ allowance N x := by
  have he := transport_scaled hd (prepare hd rfl hf h₀) hx hD hH hu
  rwa [loss,loss,scaled_out,scaled_out,←sub_div,mul_div_cancel₀ _ (pow_ne_zero _ hd.ne')] at he

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin

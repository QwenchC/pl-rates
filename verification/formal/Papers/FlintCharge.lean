import Papers.FlintDot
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

def basis (K : Couple N p.val) (δ L τ : ℝ) (F : Smooth E) (D H : Mat N) :=
  joint K δ F D H/δ+penalty N L τ (weight F D p)
def pad (L : ℝ) := 2+L^2+2*L^3
def cost (L : ℝ) := 4*L^4+L+pad L

namespace Duo
variable (U : Duo T q δ L β τ F X D H)
include U

lemma primary (ha : a∈Set.Icc (0:ℝ) 1) :
    |dot F D H p H (T.leg δ (T.span δ*a))|≤
    atSlack T δ F X D (T.span δ*a)+atSlack T δ F X H (T.span δ*a)+
    L*(joint K₀ δ F D H/δ)+pad L*penalty N L τ (weight F D p) := by
  have hd := U.data.dt
  have hl := U.data.lp
  have hx : T.span δ*a∈Set.Icc (0:ℝ) (T.span δ) :=
    ⟨mul_nonneg U.data.h.le ha.1,mul_le_of_le_one_right U.data.h.le ha.2⟩
  have hm := U.toPlay.estimate H D hx
  rw [show deltaG F H D p= -deltaG F D H p by rw [deltaG,deltaG,neg_sub],inner_neg_left,norm_neg] at hm
  have hp := U.toPlay.estimate D H hx
  have hw := U.dot_move ha
  unfold dot at hw ⊢
  have hr := penalty_nn N L τ (weight F D p)
  have h₀ := mul_le_mul_of_nonneg_left U.short (sq_nonneg δ)
  have h₁ := mul_le_mul_of_nonneg_left (U.pen p) (show 0≤δ^2*L^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd.le U.data.lim)
    (mul_nonneg (show 0≤2+L^2 by positivity) hr)
  apply le_of_mul_le_mul_left _ hd
  rw [joint,pad,mul_add,mul_add,mul_left_comm δ L,mul_div_cancel₀ _ hd.ne',← abs_of_pos hd,←abs_mul]
  rw [abs_of_pos hd]
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith! only [hm,h₀,h₁,h₂,mul_nonneg hd.le (U.toPlay.wall_pos D hx p :
      0≤atSlack T δ F X D (T.span δ*a)),mul_nonneg hl.le (U.toPlay.nonneg D),
      mul_nonneg (sq_nonneg δ) (U.fees (positions F D p.val) (positions F H p.val)),
      mul_nonneg (show 0≤δ*L^3 by positivity) hr]
  · linarith! only [hp,h₀,h₁,h₂,mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hw) hd.le,
      mul_nonneg hd.le (U.toPlay.wall_pos H hx p : 0≤atSlack T δ F X H (T.span δ*a)),
      mul_nonneg hl.le (U.toPlay.nonneg H),
      mul_nonneg (sq_nonneg δ) (U.fees (positions F H p.val) (positions F D p.val))]

lemma basis_nn : 0≤basis K₀ δ L τ F D H :=
  add_nonneg (div_nonneg U.loss_pos U.data.dt.le) (penalty_nn _ _ _ _)

lemma dots (ha : 0≤a) (hb : b≤1) (hab : b-a=1/4) :
    ∃ u∈Set.Icc a b,
      |dot F D H p H (T.leg δ (T.span δ*u))|≤cost L*basis K₀ δ L τ F D H := by
  obtain ⟨u,hu,hh⟩ := U.toPlay.sample D H ha hb hab
  refine ⟨u,hu,(U.primary (Set.Icc_subset_Icc ha hb hu)).trans ?_⟩
  rw [mul_div_assoc] at hh
  have hl := U.data.lp
  have h₀ := mul_nonneg (show 0≤pad L by unfold pad;positivity) (div_nonneg U.loss_pos U.data.dt.le)
  have h₁ := mul_nonneg (show 0≤4*L^4+L by positivity) (penalty_nn N L τ (weight F D p))
  change _ ≤ 4*L^4*(joint K₀ δ F D H/δ) at hh
  rw [cost,basis]
  linarith only [hh,h₀,h₁]
end Duo

end PL01.Family.Coin.Fixed.Core.Star.Fair

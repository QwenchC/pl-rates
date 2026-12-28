import Papers.FlintSupport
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

namespace Play
variable (S : Play T q δ L F X)
include S

lemma obstacle (D H : Mat N) (hx : x∈Set.Icc (0:ℝ) (T.span δ)) :
    ⟪deltaG F D H p, readX K₀ δ F X D (T.atStep δ x)⟫≤
    δ*atSlack T δ F X D x+δ^2*fee F (positions F D p.val) (positions F H p.val) := by
  have ht : (T.atStep δ x).t/(K₀.row δ).t∈Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg ((S.data.arc.part hx).tp S.data.dt).le S.data.row_pos.le,
      (div_le_one S.data.row_pos).mpr (S.data.arc.le_end S.data.dt hx)⟩
  have he := shift_paid S.path (positions F D p.val) (positions F H p.val) ht
  rw [atSlack,slack,Saddle.slack,gapsAt,paid_read K₀.hk.le,fee_self,
      mul_div_cancel₀ _ S.data.dt.ne',deltaG,inner_sub_left]
  simp only [Star.high,grad_eq,readX,traceX]
  linarith only [he]

lemma estimate (D H : Mat N) (hx : x∈Set.Icc (0:ℝ) (T.span δ)) :
    δ*⟪deltaG F D H p,evalVec (vectors F D) (T.leg δ x)⟫≤
    δ*atSlack T δ F X D x+δ^2*fee F (positions F D p.val) (positions F H p.val)+
    L*space K₀ δ F D+δ^2*L^2*‖deltaG F D H p‖^2 := by
  have h := S.displacement D (-deltaG F D H p) hx
  rw [inner_neg_left,inner_neg_left,norm_neg] at h
  linarith only [h,S.obstacle D H hx]
end Play

end PL01.Family.Coin.Fixed.Core.Star.Fair

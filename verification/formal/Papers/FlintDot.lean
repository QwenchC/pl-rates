import Papers.FlintTest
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

def dot (F : Smooth E) (D H : Mat N) (p : Ix N) (M : Mat N) (w : Row N) :=
  ⟪deltaG F D H p,evalVec (vectors F M) w⟫
lemma dot_eq (F : Smooth E) (D H : Mat N) (p : Ix N) (M : Mat N) (w : Row N) :
    dot F D H p M w=∑ i,w i*⟪deltaG F D H p,vectors F M i⟫ := by
  simp only [dot,evalVec,inner_sum,real_inner_smul_right]
lemma dot_add (F : Smooth E) (D H : Mat N) (p : Ix N) (M : Mat N) (w v : Row N)
    (s t : ℝ) :
    dot F D H p M (s • w+t • v)=s*dot F D H p M w+t*dot F D H p M v := by
  simp only [dot_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,mul_sum]

namespace Duo
variable (U : Duo T q δ L β τ F X D H)
include U

lemma abs_leg (ha : a∈Set.Icc (0:ℝ) 1) (i : Ix N) :
    |T.leg δ (T.span δ*a) i|≤2*L^2 := by
  have hh := U.data.box
  have h₁ := mul_le_mul (hh.one a ha) (hh.start i) (abs_nonneg _) U.data.lp.le
  have h₂ := mul_le_mul (hh.two a ha) (hh.slope i) (abs_nonneg _) U.data.lp.le
  rw [T.leg_eq U.data.stop]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos U.data.dt]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ U.data.dt.le,
    mul_le_mul_of_nonneg_right U.data.lim (sq_nonneg L)]

lemma dot_move (ha : a∈Set.Icc (0:ℝ) 1) :
    |dot F D H p H (T.leg δ (T.span δ*a))-dot F D H p D (T.leg δ (T.span δ*a))|≤
      2*L^3*penalty N L τ (weight F D p) := by
  have hn := penalty_nn N L τ (weight F D p)
  have hb := mul_le_mul_of_nonneg_right U.data.card (mul_nonneg
    (show 0≤2*L^2 by positivity) hn)
  rw [dot_eq,dot_eq,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (2*L^2*penalty N L τ (weight F D p)) ?_).trans ?_
  · intro i _
    have h := U.vel_bound i
    have h₀ := U.vel_bound p
    have hd : |⟪deltaG F D H p,deltaG F D H i⟫|≤penalty N L τ (weight F D p) := by
      refine ((abs_real_inner_le_norm _ _).trans (mul_le_mul h₀ h (norm_nonneg _)
        ((norm_nonneg _).trans h₀))).trans_eq ?_
      rw [←sq,mul_pow,penalty]
    rw [←mul_sub,abs_mul,abs_sub_comm,←inner_sub_right]
    exact mul_le_mul (U.abs_leg ha i) hd (abs_nonneg _) (by positivity)
  · simp only [nsmul_eq_mul,Ix,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    linarith only [hb]
end Duo

end PL01.Family.Coin.Fixed.Core.Star.Fair

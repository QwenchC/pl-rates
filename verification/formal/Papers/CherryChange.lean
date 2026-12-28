import Papers.CherryRounded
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

def adjust (a : Mass N) (Y W : Mat N) : Mat N := fun i j => W i j+(strip a).coef Y i j
def extra (a : Mass N) (D Y W : Mat N) := residual (strip a) D (adjust a Y W)

lemma gap_eq (a : Mass N) (D Y W : Mat N) (i j : Ix N) :
    a.coef D i j-W i j =
      (strip a).coef D i j-adjust a Y W i j+(a.coef Y i j-(0:Mat N) i j) := by
  have hs (i : Ix N) : (strip a).ζ i=a.ζ i := rfl
  have hp : (strip a).pivot=a.pivot := rfl
  have hw : (strip a).w=a.w := rfl
  have hq : (strip a).Q=0 := rfl
  simp only [adjust,Mass.coef,Mass.raw,hs,hp,hw,hq,Pi.zero_apply]
  split_ifs <;> ring

lemma adjust_fee (a : Mass N) (D Y W : Mat N) :
    residual a D W ≤ extra a D Y W+residual a Y 0 := by
  unfold extra residual
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [gap_eq,←add_mul,←add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (abs_add_le _ _) (radius_pos i.val).le) (radius_pos j.val).le

variable {b : Bonus N}
def bonusFee (r : Profile N) (m : Mix N) (b : Bonus N) :=
  extra (prices r.p r.δ r.price r.last) (m.plus r) m.orig (priceRow r m b 1)+
  extra (prices r.p r.δ r.price r.last) (m.minus r) m.orig (priceRow r m b (-1))

lemma both_fee (r : Profile N) (m : Mix N) (b : Bonus N) :
    totalFee r m b ≤ bonusFee r m b+
      2*residual (prices r.p r.δ r.price r.last) m.orig 0 := by
  unfold totalFee bonusFee
  rw [two_mul,add_add_add_comm]
  exact add_le_add (adjust_fee _ _ _ _) (adjust_fee _ _ _ _)

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin

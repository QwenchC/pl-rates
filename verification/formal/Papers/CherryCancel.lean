import Papers.CherryFund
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
variable {b : Bonus N}

def strip (a : Mass N) : Mass N := {a with Q:=0}
def carry (r : Profile N) (m : Mix N) (b : Bonus N) : Mat N := fun i j =>
  let w := strip (prices r.p r.δ r.price r.last)
  if i < r.p ∧ j < r.p then w.coef (m.plus r) i j-w.coef m.orig i j-b.target r m 1 i j else 0
def priceRow (r : Profile N) (m : Mix N) (b : Bonus N) (σ : ℝ) : Mat N :=
  fun i j => b.target r m σ i j+σ*carry r m b i j

lemma Duel.cancel (w : Duel r m F X) (b : Bonus N) :
    linear (carry r m b) (record F (m.plus r))=linear (carry r m b) (record F (m.minus r)) := by
  unfold linear
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : i < r.p ∧ j < r.p
  · rw [gram_record,gram_record,w.pair he.1,w.pair he.2]
  simp only [carry,ite_eq_right he,zero_mul]

lemma split_price (r : Profile N) (m : Mix N) (b : Bonus N) (σ : ℝ) (D : Mat N) :
    linear (priceRow r m b σ) D=linear (b.target r m σ) D+σ*linear (carry r m b) D := by
  simp only [linear,priceRow,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

lemma Duel.offset (w : Duel r m F X) (b : Bonus N) :
    linear (priceRow r m b 1) (record F (m.plus r))+
      linear (priceRow r m b (-1)) (record F (m.minus r))=
    linear (b.target r m 1) (record F (m.plus r))+
      linear (b.target r m (-1)) (record F (m.minus r)) := by
  rw [split_price,split_price,w.cancel]
  ring

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin

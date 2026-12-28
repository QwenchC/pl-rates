import Papers.LaurelPrefix
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Finset
variable {N i j k : ℕ} {δ x y a b e t : ℝ} {p q : Ix N} {D M W : Mat N}
  {A : Jet (Ix N)} {h : ℕ → ℝ}

structure Mass (N : ℕ) where
  pivot : Ix N
  α : ℝ
  w : Star.Row N
  Q : Mat N

namespace Mass
variable (m : Mass N)
def ζ (i : Ix N) := 1-(∑ j, if i ≤ j then m.w j else 0)+
    (if i ≤ m.pivot then Saddle.total m.w-m.α else 0)

lemma rows (f : Star.Row N) :
    ∑ i, m.ζ i*f i=
    subtotal (Fin.last N) f-(∑ j,m.w j*subtotal j f)+
      (Saddle.total m.w-m.α)*subtotal m.pivot f := by
  simp only [ζ,sub_mul,add_mul,one_mul,sum_mul,sum_add_distrib,sum_sub_distrib,
    subtotal,ite_mul,zero_mul,Fin.le_last,ite_true,mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm (f:=fun i j : Ix N => if i ≤ j then m.w j*f i else 0)]

lemma tails (D M : Mat N) (h : ℕ → ℝ) :
    ∑ i,m.ζ i*addRow D M h i=
    account D M h (Fin.last N)-(∑ j,m.w j*(account D M h j-account D M h m.pivot))-
      m.α*account D M h m.pivot := by
  rw [m.rows]
  simp only [account_eq,Saddle.total,mul_sub,sum_sub_distrib,sum_mul,sub_mul]
  ring
end Mass

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts

import Papers.SpireModel
import Papers.SpireFlat
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}

def pair (U : Row N) (p q : Ix N) := if p=q then U p^2 else 2*U p*U q

lemma charge_bump (A : Jet (Ix N)) (p q : Ix N) : Saddle.charge (bump p q) A=A.second p q := by
  simp [Saddle.charge,bump,mul_ite,sum_ite_irrel]

lemma Cold.sum (h : Cold M A) : Saddle.total A.first=A.len*Saddle.mass M := by
  simp only [Saddle.total,h.2.2.1,Saddle.mass,weightI,mul_sum]

lemma Cold.atom_fee (h : Cold M A) (p q : Ix N) :
    Saddle.charge (atom p q) A=A.len*Saddle.speed M*pair (Saddle.coef M Finset.univ) p q := by
  rw [atom,pair]
  split
  next e =>
    rw [charge_bump,h.2.2.2,e]
    ring
  rw [show Saddle.charge (bump p q+bump q p) A = Saddle.charge (bump p q) A+Saddle.charge (bump q p) A by
    simp only [Saddle.charge,Pi.add_apply,mul_add,sum_add_distrib]]
  rw [charge_bump,charge_bump,h.2.2.2,h.2.2.2]
  ring

lemma tariff_eq (h : Cold M A) (hm : 0<Saddle.mass M) (hz : 0<A.len) (ht : A.t=Saddle.speed M)
    (k : ℕ) (D : Mat N) (p q : Ix N) :
    tariff k 0 (Saddle.mass M) A D (atom p q)=pair (Saddle.coef M Finset.univ) p q := by
  rw [tariff,Saddle.bound,h.sum,h.atom_fee,ht]
  simp only [zero_pow (by decide : 2≠0),zero_mul,zero_add]
  have hs := speed_square hm
  generalize pair (Saddle.coef M Finset.univ) p q=y
  field_simp
  linear_combination y*hs

lemma taxD_zero (k : ℕ) (m : ℝ) (A : Jet (Ix N)) (D M : Mat N) (p q : Ix N) :
    taxD k 0 m A D M p q=0 := by simp [taxD,tariff,Saddle.bound]

end PL01.Family.Coin.Fixed.Core.Star

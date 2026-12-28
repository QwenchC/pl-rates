import Papers.LoomTerms
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}

lemma impact_slide (M P : Mat N) (A : Jet (Ix N)) (k : ℕ) (t : ℝ) (p q : Ix N) :
    dotV (theta A) (impact k (M+t • P) p q) =
      dotV (theta A) (impact k M p q)+t*dotV (theta A) (impact k P p q) := by
  simp only [dotV,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [impact,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma column_slide (hk : k≤N) (hp : q<p) (M P : Mat N) (δ t : ℝ) (B : Slot N) (A : Jet (Ix N)) :
    column k δ B A (M+t • P) p q=column k δ B A M p q+t*column k δ B A P p q := by
  rw [column,column,column,taxD_eq hp hk,taxD_eq hp hk,taxD_eq hp hk,impact_slide]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma Point.cross (K : Point k δ B A) (hk : k<N) (V P : Mat N) (hs : symm P) (t : ℝ) :
    remainder k δ B A (table B+t • V) (matrix B+t • P)=
      t^2*lowerProd V (column k δ B A P) := by
  have h : symm (matrix B+t • P) := by
    intro i j
    simp only [Pi.add_apply,Pi.smul_apply,K.price.shape i j,hs i j]
  rw [K.increment hk h]
  simp only [lowerProd,mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  split
  next he =>
    rw [column_slide hk.le he]
    have e : column k δ B A (matrix B) p q=0 := sub_eq_zero.mpr (K.station he)
    simp only [e,Pi.smul_apply,smul_eq_mul]
    ring
  ring

end PL01.Family.Coin.Fixed.Core.Star

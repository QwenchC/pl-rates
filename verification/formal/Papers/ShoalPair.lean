import Papers.ShoalQuote
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {F : Finset (Ix N)} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

def strike (P Q : Panel N) := (∑ i,∑ j,P.1 i j*Q.1 i j)+dotV P.2 Q.2

def cash (P : Panel N) : Panel N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := strike P
      map_add' := by
        intro X Y
        simp only [strike,Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,sum_add_distrib,dotV]
        ring
      map_smul' := by
        intro r X
        simp only [strike,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,dotV,
          RingHom.id_apply,mul_left_comm _ r,mul_sum,mul_add] }

def linearCash (N : ℕ) : Panel N →L[ℝ] Panel N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := cash
      map_add' := by
        intro X Y
        apply ContinuousLinearMap.ext
        intro p
        change strike (X+Y) p=strike X p+strike Y p
        simp only [strike,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,sum_add_distrib,dotV]
        ring
      map_smul' := by
        intro r X
        apply ContinuousLinearMap.ext
        intro p
        change strike (r • X) p=r*strike X p
        simp only [strike,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,dotV,
          mul_assoc,mul_sum,mul_add] }

lemma cash_act (P Q : Panel N) : linearCash N P Q=strike P Q := rfl

lemma priced (δ : ℝ) (A : Jet (Ix N)) (P : Panel N) :
    linearCash N (frozen δ A) P=Saddle.bound δ A P.1 P.2 := by
  rw [cash_act,strike,dotV,frozen,Saddle.bound,Saddle.charge,dotV]
  simp only [mul_add,mul_sum,sum_div]
  rw [add_comm]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma cash_flat (M : Mat N) (P : Panel N) :
    linearCash N (bill0 M) P=form P.1 (Saddle.coef M Finset.univ) (Saddle.coef M Finset.univ)/
      (2*Saddle.mass M^2) := by
  rw [cash_act,strike,dotV,bill0,form]
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,add_zero,act,mul_sum,sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end PL01.Family.Coin.Fixed.Core.Star

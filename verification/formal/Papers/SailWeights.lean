import Papers.SailChain
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

def dotV (V W : Vec ι) := ∑ i,V i*W i
def impulse (M : Grid ι) (I : Finset ι) (A : Jet ι) : Vec ι :=
  fun i => 1-act M (aimed M I A) i

lemma Route.reg (H : Route M δ I A) : regular M Finset.univ := by
  induction H with
  | start h _ => exact h
  | step _ _ _ _ ih => exact ih

lemma Route.mass_pos (H : Route M δ I A) : 0< mass M := by
  induction H with
  | start _ h => exact h
  | step _ _ _ _ ih => exact ih

lemma Route.cold (H : Route M 0 I A) :
    A.t=speed M ∧ A.v=(launch M).v ∧ A.L=1/speed M := by
  induction H with
  | start => exact ⟨rfl,rfl,rfl⟩
  | step _ _ _ _ ih => simp [fly,ih]

lemma Route.aim_sum (H : Route M 0 I A) (J : Finset ι) :
    total (aimed M J A)=0 := by
  have e : ∑ i,A.v i=speed M*mass M := by
    rw [H.cold.2.1,mass,weightI,total,mul_sum];rfl
  rw [total]
  simp only [aimed,←sum_div,sum_sub_distrib,←mul_sum,e,H.cold.1]
  have h := speed_square H.mass_pos
  have eq : ∑ i,coef M J i=weightI M J := rfl
  rw [eq]
  exact div_eq_zero_iff.mpr (Or.inl (by linear_combination -(weightI M J)*h))

lemma Route.impulse_sum (H : Route M 0 I A) (h : symm M) (J : Finset ι) :
    dotV (coef M Finset.univ) (impulse M J A)=mass M := by
  have e : form M (aimed M J A) (coef M Finset.univ)=0 := by
    have he : ∀ i, act M (coef M Finset.univ) i=1 := fun i => H.reg.active (mem_univ i)
    simpa only [form,he,mul_one] using (show ∑ i,aimed M J A i=0 from H.aim_sum J)
  rw [h.flip] at e
  simp only [dotV,impulse,mul_sub,mul_one,sum_sub_distrib]
  rw [show ∑ i,coef M Finset.univ i*act M (aimed M J A) i=0 from e,sub_zero]
  rfl

end PL01.Family.Coin.Fixed.Core.Saddle

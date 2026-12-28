import Papers.WakeScore
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : ι → E} {Z : E} {P : ℝ → E}

variable {T : ℝ} {H : Vec ι} {X : ℝ → E}
variable {N : Grid ι}

namespace Trial
variable (K : Trial G N δ T H X τ)
include K

lemma wall_d (D : Axis M I A.t) (hx : dilation M δ I A.t x≠0) (Y : E) :
    HasDerivAt (fun y => dotV (theta (fly M δ I A y)) (slack G δ T H τ Y (fly M δ I A y)))
      (price M δ I A x*dotV (coef M I) (slack G δ T H τ Y (fly M δ I A x))+
      (T/τ)^2*(fly M δ I A x).t*dilation M δ I A.t x*total (theta (fly M δ I A x))) x := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (theta_d D hx i).mul (K.fixed_d (M:=M) (I:=I) (A:=A) (x:=x) Y i)
  convert! h using 1
  simp only [dotV,total,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma path_test (D : Axis M I A.t) (Z : E) (x : ℝ) :
    HasDerivAt (fun y => ⟪Z,evalVec G (fly M δ I A y).path⟫)
      (dilation M δ I A.t x*⟪Z,velocity G (fly M δ I A x)⟫) x := by
  simp only [right_vec,velocity]
  have h := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (path_d K.scale D i x).mul_const ⟪Z,G i⟫)
  convert! h using 1
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

def term (G : ι → E) (N : Grid ι) (T τ : ℝ) (Z : E) (c : ℝ) (A : Jet ι) :=
  (T/τ)^2*A.L/2+A.L*form N A.v A.v/2+⟪Z,velocity G A⟫+c

lemma loss_d (D : Axis M I A.t) (hx : dilation M δ I A.t x≠0)
    (R : Route M δ I (fly M δ I A x)) (Y Z : E) (c : ℝ) :
    HasDerivAt (fun t => loss G N δ T H τ Y Z c (fly M δ I A t))
      (price M δ I A x*dotV (coef M I) (slack G δ T H τ Y (fly M δ I A x))+
       dilation M δ I A.t x*term G N T τ Z c (fly M δ I A x)) x := by
  have h₁ := (((time_d M δ I A x).const_mul ((T/τ)^2)).div_const 2).mul (total_first_d hx)
  have h₂ := ((K.wall_d D hx Y).sub h₁).add ((charge_d N K.scale D hx).div_const 2)
  have h₃ := (h₂.add_const (⟪Z,Y⟫/δ)).add (K.path_test D Z x)
  convert! h₃.add ((length_d M δ I A x).const_mul c) using 1
  have e := R.even
  unfold balance at e
  unfold term
  linear_combination -(T/τ)^2*dilation M δ I A.t x/2*e
end Trial

end PL01.Family.Coin.Fixed.Core.Saddle

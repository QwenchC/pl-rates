import Papers.WakeGain
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}
variable {N : Grid ι}

def charge (M : Grid ι) (A : Jet ι) := ∑ i,∑ j,A.second i j*M i j
def balance (δ : ℝ) (A : Jet ι) := A.t*total (theta A)-A.L-δ*total A.first
def value (δ : ℝ) (M : Grid ι) (A : Jet ι) :=
  δ*dotV (theta A) A.gap-A.t/2*total A.first+charge M A/2

lemma total_theta_d (K : Axis M I A.t) (hx : dilation M δ I A.t x≠0) :
    HasDerivAt (fun y => total (theta (fly M δ I A y)))
      (price M δ I A x*weightI M I) x := by
  unfold total weightI
  rw [total,mul_sum]
  exact HasDerivAt.fun_sum fun i _ => theta_d K hx i

lemma total_first_d (hx : dilation M δ I A.t x≠0) :
    HasDerivAt (fun y => total (fly M δ I A y).first)
      (dilation M δ I A.t x*total (theta (fly M δ I A x))) x := by
  simp only [total,mul_sum]
  exact HasDerivAt.fun_sum fun i _ => first_d i hx

lemma charge_d (N : Grid ι) (hd : 0<δ) (K : Axis M I A.t) (hx : dilation M δ I A.t x≠0) :
    HasDerivAt (fun y => charge N (fly M δ I A y))
      (dilation M δ I A.t x*(fly M δ I A x).L*form N (fly M δ I A x).v (fly M δ I A x).v) x := by
  have he := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
      (second_d hd K i j hx).mul_const (N i j)
  convert! he using 1
  simp only [form,act,mul_sum,theta]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma balance_d (K : Axis M I A.t) (hx : dilation M δ I A.t x≠0) :
    HasDerivAt (fun y => balance δ (fly M δ I A y)) 0 x := by
  convert! (((time_d M δ I A x).mul (total_theta_d K hx)).sub
    (intensity_d K hx)).sub ((total_first_d hx).const_mul δ) using 1
  ring

end PL01.Family.Coin.Fixed.Core.Saddle

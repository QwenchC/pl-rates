import Papers.SailLeg
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

lemma rotation_id (δ f u v x : ℝ) :
    C (δ*f) x*rot δ f u v x-S (δ*f) x*(δ*rot δ f v (-(f^2)*u) x)=u := by
  unfold rot
  linear_combination u*wave_sq (δ*f) x

lemma rotation_quot (h : rot δ f 1 v x≠0) :
    HasDerivAt (fun y => S (δ*f) y/rot δ f 1 v y) (1/(rot δ f 1 v x)^2) x := by
  have he := (s_d (δ*f) x).div (rot_d δ f 1 v x) h
  rw [rotation_id] at he
  exact he

lemma dilation_d (M : Grid ι) (δ : ℝ) (I : Finset ι) (A : Jet ι) (x : ℝ) :
    HasDerivAt (dilation M δ I A.t) (-δ*freq M I A.t^2*(fly M δ I A x).t) x := by
  convert! rot_d δ (freq M I A.t) 1 (bend M I A.t) x using 1
  rw [fly_t]
  unfold bend rot
  ring

variable (K : Axis M I A.t)
include K

lemma velocity_eq (δ x : ℝ) (i : ι) :
    (fly M δ I A x).v i=dilation M δ I A.t x*A.v i+
    δ*coef M I i/denom M I A.t*S (δ*freq M I A.t) x := by
  rw [fly_v,dilation,bend,K.square]
  unfold rot aimed
  ring

lemma theta_eq (hx : dilation M δ I A.t x≠0) (i : ι) :
    theta (fly M δ I A x) i=theta A i+
    (δ*A.L*coef M I i/denom M I A.t)*(S (δ*freq M I A.t) x/dilation M δ I A.t x) := by
  rw [theta,theta,velocity_eq K]
  change A.L/dilation M δ I A.t x*_=_
  field_simp

lemma theta_d (hx : dilation M δ I A.t x≠0) (i : ι) :
    HasDerivAt (fun y => theta (fly M δ I A y) i) (price M δ I A x*coef M I i) x := by
  have hq := rotation_quot (v:=bend M I A.t) (f:=freq M I A.t) (δ:=δ) (x:=x) hx
  have hc := (rot_d δ (freq M I A.t) 1 (bend M I A.t) x).continuousAt
  have hd := (hq.const_mul (δ*A.L*coef M I i/denom M I A.t)).const_add (theta A i)
  have he : δ*A.L*coef M I i/denom M I A.t*(1/dilation M δ I A.t x^2)=
      price M δ I A x*coef M I i := by rw [price];ring
  rw [←he]
  apply hd.congr_of_eventuallyEq
  filter_upwards [hc.eventually_ne hx] with y hy
  exact theta_eq K hy i

lemma intensity_d (hx : dilation M δ I A.t x≠0) :
    HasDerivAt (fun y => (fly M δ I A y).L)
      (price M δ I A x*weightI M I*(fly M δ I A x).t) x := by
  convert! (hasDerivAt_const x A.L).div (dilation_d M δ I A x) hx using 1
  rw [K.square,price]
  ring

end PL01.Family.Coin.Fixed.Core.Saddle

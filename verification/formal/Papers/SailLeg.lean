import Papers.SailAim
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

def theta (A : Jet ι) : Vec ι := fun i => A.L*A.v i

def price (M : Grid ι) (δ : ℝ) (I : Finset ι) (A : Jet ι) (x : ℝ) :=
  δ*A.L/(denom M I A.t*dilation M δ I A.t x^2)

structure Leg (M : Grid ι) (δ : ℝ) (I : Finset ι) (A : Jet ι) (h : ℝ) : Prop where
  axis : Axis M I A.t
  dir : ∀ i∈I,0<coef M I i
  drift : ∀ i∉I,0<1-act M (aimed M I A) i
  c : ∀ x∈Icc (0:ℝ) h,0<C (δ*freq M I A.t) x
  s : ∀ x∈Icc (0:ℝ) h,0≤S (δ*freq M I A.t) x
  scale : ∀ x∈Icc (0:ℝ) h,0<dilation M δ I A.t x

lemma time_d (M : Grid ι) (δ : ℝ) (I : Finset ι) (A : Jet ι) (x : ℝ) :
    HasDerivAt (fun y => (fly M δ I A y).t) (δ*dilation M δ I A.t x) x :=
  rot_d δ (freq M I A.t) A.t 1 x
lemma length_d (M : Grid ι) (δ : ℝ) (I : Finset ι) (A : Jet ι) (x : ℝ) :
    HasDerivAt (fun y => (fly M δ I A y).len) (dilation M δ I A.t x) x :=
  (mean_d δ (freq M I A.t) 1 (bend M I A.t) x).const_add _
lemma first_d (i : ι) (hx : dilation M δ I A.t x≠0) :
    HasDerivAt (fun y => (fly M δ I A y).first i)
      (dilation M δ I A.t x*theta (fly M δ I A x) i) x := by
  convert! ((mean_d δ (freq M I A.t) (A.v i) (aimed M I A i) x).const_mul A.L).const_add
    (A.first i) using 1
  simp only [theta,fly]
  field_simp

variable (hd : 0<δ) (K : Axis M I A.t)
include hd K

lemma path_d (i : ι) (x : ℝ) :
    HasDerivAt (fun y => (fly M δ I A y).path i)
      ((fly M δ I A x).v i*dilation M δ I A.t x) x :=
  (moment_d hd K.fp (A.v i) (δ*aimed M I A i) 1 (bend M I A.t) x).const_add _

lemma gap_d (i : ι) (x : ℝ) :
    HasDerivAt (fun y => (fly M δ I A y).gap i)
      ((fly M δ I A x).d i*dilation M δ I A.t x) x :=
  (moment_d hd K.fp (A.d i) (1-act M (aimed M I A) i) 1 (bend M I A.t) x).const_add _

lemma second_d (i j : ι) (hx : dilation M δ I A.t x≠0) :
    HasDerivAt (fun y => (fly M δ I A y).second i j)
      (dilation M δ I A.t x*theta (fly M δ I A x) i*(fly M δ I A x).v j) x := by
  convert! ((moment_d hd K.fp (A.v i) (δ*aimed M I A i) (A.v j) (aimed M I A j) x).const_mul
    A.L).const_add (A.second i j) using 1
  simp only [theta,fly]
  change _=A.L*(rot _ _ _ _ _*_)
  field_simp

end PL01.Family.Coin.Fixed.Core.Saddle

import Papers.SailCramer
import Papers.SailDiagonal
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- t is physical time, v is the coefficient vector of a unit velocity,
d is (t-Mv)/δ. The last five fields accumulate the rescaled duration,
displacement, integrated gaps, first and second dual moments. -/
structure Jet (ι : Type*) where
  t : ℝ
  v : Vec ι
  d : Vec ι
  L : ℝ
  len : ℝ
  path : Vec ι
  gap : Vec ι
  first : Vec ι
  second : Grid ι

def launch (M : Grid ι) : Jet ι where
  t := speed M
  v i := speed M*coef M Finset.univ i
  d := 0
  L := 1/speed M
  len := 0
  path := 0
  gap := 0
  first := 0
  second := 0

def denom (M : Grid ι) (I : Finset ι) (t : ℝ) := 1-weightI M I*t^2
def freq (M : Grid ι) (I : Finset ι) (t : ℝ) := √(weightI M I/denom M I t)
def aimed (M : Grid ι) (I : Finset ι) (A : Jet ι) : Vec ι :=
  fun i => (coef M I i-weightI M I*A.t*A.v i)/denom M I A.t
def bend (M : Grid ι) (I : Finset ι) (t : ℝ) := -(freq M I t)^2*t
def dilation (M : Grid ι) (δ : ℝ) (I : Finset ι) (t x : ℝ) :=
  rot δ (freq M I t) 1 (bend M I t) x

def fly (M : Grid ι) (δ : ℝ) (I : Finset ι) (A : Jet ι) (x : ℝ) : Jet ι :=
  let F := freq M I A.t
  let D := aimed M I A
  let R := bend M I A.t
  { t := rot δ F A.t 1 x
    v := fun i => rot δ F (A.v i) (D i) x
    d := fun i => shift δ F (A.d i) (1-act M D i) x
    L := A.L/dilation M δ I A.t x
    len := A.len+mean δ F 1 R x
    path := fun i => A.path i+moment δ F (A.v i) (δ*D i) 1 R x
    gap := fun i => A.gap i+moment δ F (A.d i) (1-act M D i) 1 R x
    first := fun i => A.first i+A.L*mean δ F (A.v i) (D i) x
    second := fun i j => A.second i j+A.L*moment δ F (A.v i) (δ*D i) (A.v j) (D j) x }

def plan (M : Grid ι) (δ : ℝ) (A : Jet ι) : List (Finset ι × ℝ) → Jet ι
  | [] => A
  | (I,x)::xs => plan M δ (fly M δ I A x) xs

variable (M : Grid ι) (I : Finset ι) (A : Jet ι)

@[simp] lemma dilation_zero (δ : ℝ) (t : ℝ) : dilation M δ I t 0=1 := by simp [dilation]
@[simp] lemma dilation_flat (x : ℝ) (t : ℝ) : dilation M 0 I t x=1 := by simp [dilation]
@[simp] lemma fly_zero (δ : ℝ) : fly M δ I A 0=A := by
  cases A
  simp [fly]

@[simp] lemma fly_t (δ x : ℝ) : (fly M δ I A x).t=rot δ (freq M I A.t) A.t 1 x := rfl
@[simp] lemma fly_v (δ x : ℝ) (i : ι) :
    (fly M δ I A x).v i=rot δ (freq M I A.t) (A.v i) (aimed M I A i) x := rfl
@[simp] lemma fly_d (δ x : ℝ) (i : ι) :
    (fly M δ I A x).d i=shift δ (freq M I A.t) (A.d i) (1-act M (aimed M I A) i) x := rfl

lemma fly_time (δ x : ℝ) :
    (fly M δ I A x).t=A.t+δ*((fly M δ I A x).len-A.len) := by
  simp only [fly,rot,mean,add_sub_cancel_left,bend]
  have h : cos (δ*freq M I A.t*x)=1-2*sin (δ*freq M I A.t*(x/2))^2 := by
    have hc := cos_two_mul' (δ*freq M I A.t*(x/2))
    rw [show 2*(δ*freq M I A.t*(x/2))=δ*freq M I A.t*x by ring] at hc
    linarith only [hc,cos_sq_add_sin_sq (δ*freq M I A.t*(x/2))]
  rw [←wave_mul] at h
  change C _ _=_ at h
  rw [h]
  ring

end PL01.Family.Coin.Fixed.Core.Saddle

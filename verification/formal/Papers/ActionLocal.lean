import Papers.ActionTail
/-! IV §§8–9. First-order balance equations. In these coordinates r=s/c,
d=Δ M and g,j,h are the three edge densities multiplied by Δ. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] 

structure State where
  A : ℝ
  d : ℝ
  H : ℝ
  N : ℝ
  r : ℝ
  t : ℝ
  I : ℝ
  G : ℝ
  J : ℝ
  T : ℝ

structure Weights where
  δ : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  g : ℝ
  j : ℝ
  h : ℝ

structure Local (U V : State) (R : Weights) : Prop where
  link : U.H=U.N+U.d
  diff : V.H=V.N+V.d
  step : V.r=(R.u+R.v*U.A)*U.r-R.v*U.H
  tilt : V.t=(R.u+R.v*U.A)*U.t-R.v*(U.N+U.d*U.t)
  ks : V.A*U.r+U.A*V.r-V.H=R.w*U.r-R.u*(U.A*U.r-U.H)
  kt : (V.A-V.d)*U.t+(U.A-U.d)*V.t-V.N=
    (1-R.δ)*R.w*U.t-R.u*((U.A-U.d)*U.t-U.N)
  density : V.d=R.j-R.g-R.h-R.δ*R.w
  out : (1-U.r)*R.g=R.δ*R.w*U.r-U.d*V.r+U.r*R.h
  into : (1-U.t)*R.j=U.d*V.t-R.δ*R.w*U.t
  gap : U.t<U.r
  room : U.t<1
  ps : R.h/(1-U.t)≤R.j+R.g+R.h-R.v*U.d^2
  signs : 0≤R.g ∧ 0≤R.j ∧ 0≤R.h

namespace State
variable (U : State)
def n := (1-U.t)/(U.r-U.t)
def b (R : Weights) := R.h/(1-U.t)
def a (R : Weights) := R.j+R.g+R.h-R.v*U.d^2-U.b R
def mixed (R : Weights) := R.δ*R.w+R.g+R.h-R.u*U.d-R.v*U.d*U.A
def zz (V : State) (R : Weights) := R.w-V.A-2*R.u*U.A-R.v*U.A^2
end State
namespace Local
variable {U V : State} {R : Weights}
variable (L : Local U V R)
include L

lemma n_id : U.n*(U.r-U.t)=1-U.t := div_mul_cancel₀ _ (sub_pos.mpr L.gap).ne'
lemma b_id : U.b R*(1-U.t)=R.h := div_mul_cancel₀ _ (sub_pos.mpr L.room).ne'
lemma positive : 0≤U.a R ∧ 0≤U.b R :=
  ⟨sub_nonneg.mpr L.ps,div_nonneg L.signs.2.2 (sub_nonneg.mpr L.room.le)⟩

lemma out_eq : R.g-R.v*U.d*U.H=U.mixed R*U.r := by
  unfold State.mixed
  linear_combination L.out-U.d*L.step
lemma in_eq :
    -R.j-R.v*U.d*U.N=(U.mixed R-U.a R-U.b R)*U.t := by
  unfold State.a State.mixed
  linear_combination -L.into-U.d*L.tilt
lemma mixed_eq : U.mixed R=U.a R*U.n := by
  apply mul_right_cancel₀ (sub_pos.mpr L.gap).ne'
  have h : R.j+R.g+R.h-R.v*U.d^2=U.a R+U.b R := by rw [State.a,sub_add_cancel]
  linear_combination -L.out_eq+L.in_eq-R.v*U.d*L.link+L.b_id-U.a R*L.n_id+h
end Local
end PL01.Family.PG.Action

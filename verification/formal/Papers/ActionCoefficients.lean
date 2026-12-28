import Papers.ActionLocal
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] 

namespace Local
variable {U V : State} {R : Weights}
variable (L : Local U V R)
include L

lemma h_bal : V.H+(R.u+R.v*U.A)*U.H= -U.zz V R*U.r := by
  unfold State.zz
  linear_combination -L.ks+U.A*L.step

lemma n_bal : V.N+(R.u+R.v*U.A)*U.N+R.j= -U.zz V R*U.t+U.mixed R*U.t := by
  have h := L.in_eq
  unfold State.a State.mixed at h
  unfold State.zz State.mixed
  linear_combination -L.kt+(U.A-U.d)*L.tilt-U.t*L.density-h

lemma zz_eq : U.zz V R=U.a R*U.n^2 := by
  have h : U.zz V R*(U.r-U.t)=U.mixed R*(1-U.t) := by
    have hx : V.d+(R.u+R.v*U.A)*U.d-R.j= -U.mixed R := by
      unfold State.mixed
      linear_combination L.density
    linear_combination L.h_bal-L.n_bal-L.diff-(R.u+R.v*U.A)*L.link-hx
  apply mul_right_cancel₀ (sub_pos.mpr L.gap).ne'
  rw [h,L.mixed_eq,← L.n_id]
  ring

lemma zp : V.H+(R.u+R.v*U.A)*U.H= -U.a R*U.n*(U.n*U.r) := by
  rw [L.h_bal,L.zz_eq];ring

lemma zy : V.N+(R.u+R.v*U.A)*U.N+R.j= -U.a R*U.n*((U.n-1)*U.t) := by
  rw [L.n_bal,L.zz_eq,L.mixed_eq];ring

lemma qp : R.g-R.v*U.d*U.H=U.a R*(U.n*U.r) := by
  rw [L.out_eq,L.mixed_eq];ring

lemma qy : -R.j-R.v*U.d*U.N=U.a R*((U.n-1)*U.t)-U.b R*U.t := by
  rw [L.in_eq,L.mixed_eq];ring

lemma pp : -(V.H*U.r+U.H*V.r)-R.v*U.H^2=U.a R*(U.n*U.r)^2 := by
  linear_combination -U.r*L.zp-U.H*L.step

lemma py : -(V.H*U.t+U.H*V.t)-U.t*R.g-R.v*U.H*U.N=
    U.a R*(U.n*U.r)*((U.n-1)*U.t) := by
  linear_combination -U.t*L.zp-U.H*L.tilt-U.t*L.qp

lemma yy : -(V.N*U.t+U.N*V.t)-R.v*U.N^2=U.a R*((U.n-1)*U.t)^2+U.b R*U.t^2 := by
  linear_combination -U.t*L.zy-U.N*L.tilt-U.t*L.qy
end Local
end PL01.Family.PG.Action

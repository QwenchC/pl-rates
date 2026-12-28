import Papers.ActionCoefficients
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] 
variable {p ℓ β : ℝ} {x y z : E}

def gram (Z Q P Y : E) (zz qq pp yy zq zp zy qp qy py : ℝ) :=
  (zz*‖Z‖^2 + qq*‖Q‖^2 + pp*‖P‖^2 + yy*‖Y‖^2)/2 +
  zq*⟪Z,Q⟫ + zp*⟪Z,P⟫ + zy*⟪Z,Y⟫ + qp*⟪Q,P⟫ + qy*⟪Q,Y⟫ + py*⟪P,Y⟫

lemma gram_sq (Z Q P Y : E) (a b n r t : ℝ) :
    gram Z Q P Y (a*n^2) (a+b) (a*(n*r)^2) (a*((n-1)*t)^2+b*t^2)
      (-a*n) (-a*n*(n*r)) (-a*n*((n-1)*t)) (a*(n*r)) (a*((n-1)*t)-b*t)
      (a*(n*r)*((n-1)*t)) =
      a/2*‖Q-n • Z+(n*r) • P+((n-1)*t) • Y‖^2+b/2*‖Q-t • Y‖^2 := by
  unfold gram
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_right,real_inner_comm]
  ring

def energy (U V : State) (R : Weights) (Z Q P Y : E) :=
  gram Z Q P Y (U.zz V R) (R.j+R.g+R.h-R.v*U.d^2)
    (-(V.H*U.r+U.H*V.r)-R.v*U.H^2)
    (-(V.N*U.t+U.N*V.t)-R.v*U.N^2)
    (-U.mixed R)
    (V.H+(R.u+R.v*U.A)*U.H)
    (V.N+(R.u+R.v*U.A)*U.N+R.j)
    (R.g-R.v*U.d*U.H)
    (-R.j-R.v*U.d*U.N)
    (-(V.H*U.t+U.H*V.t)-U.t*R.g-R.v*U.H*U.N)

theorem Local.square {U V : State} {R : Weights} (L : Local U V R) (Z Q P Y : E) :
    0≤energy U V R Z Q P Y := by
  have e : R.j+R.g+R.h-R.v*U.d^2=U.a R+U.b R := by rw [State.a,sub_add_cancel]
  rw [energy,L.zz_eq,e,L.pp,L.yy,L.mixed_eq,L.zp,L.zy,L.qp,L.qy,L.py,← neg_mul,gram_sq]
  obtain ⟨h1,h2⟩ := L.positive
  positivity
end PL01.Family.PG.Action

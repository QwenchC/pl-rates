import Papers.ActionRadial
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] 
variable {p ℓ β : ℝ} {x y z : E}
variable {K L α c w a b m k σ Jx δ J M d ρ r T e g ξ j df : ℝ} {X Y P Z : E} {U : State}

namespace Line

def debit (a b m k : ℝ) (X Y : E) :=
  -k/2*(a*‖X‖^2-2*m*a*⟪X,Y⟫+m*b*‖Y‖^2)

structure Terminal (ℓ β L w m k σ M Jx : ℝ) (U : State) : Prop where
  low : ℓ<β
  hi : β<1
  mn : 0≤M
  sn : 0≤σ
  sp : 0<U.r
  se : U.r<1
  gap : U.t<U.r
  sum : U.H=U.N+U.d
  first : U.H=(U.A+w)*U.r-w
  second : U.N=(U.A+w-U.d)*U.t-w
  end1 : w*(1-U.r)=L*(1-β)
  end2 : w*(1-U.t)=L*(β-ℓ)
  bal1 : L=k+σ*(1-β)
  bal2 : L=m*k+σ*(β-ℓ)
  price : U.d=(1-ℓ)*M
  avg : U.T=U.G-k+M*U.r*(1-U.t)
  charge : Jx=σ*(1-β)+U.G+M*U.r-U.J
  final_sign : 0≤Jx
namespace Terminal
variable (A : Terminal ℓ β L w m k σ M Jx U)
include A
lemma pos : 0≤U.d := A.price.symm ▸ mul_nonneg (sub_nonneg.mpr (A.low.trans A.hi).le) A.mn
lemma rem : 0≤U.A+w-U.d := by
  have e : (U.A+w-U.d)*(U.r-U.t)=U.d*(1-U.r) := by
    linear_combination -A.first+A.second+A.sum
  exact nonneg_of_mul_nonneg_left (e.symm ▸ mul_nonneg A.pos (sub_nonneg.mpr A.se.le))
    (sub_pos.mpr A.gap)
lemma xy :
    L*(β-ℓ)+U.d*U.r*U.t+k*m*(1-β)+(1-ℓ)*(U.T-U.J) =
    -σ*(1-β)*(β-ℓ)+(1-ℓ)*Jx := by
  linear_combination (1-ℓ)*A.bal1-(1-β)*A.bal2+U.r*U.t*A.price+
    (1-ℓ)*A.avg-(1-ℓ)*A.charge
end Terminal
end Line
end PL01.Family.PG.Action

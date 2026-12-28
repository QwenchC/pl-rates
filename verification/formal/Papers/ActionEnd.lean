import Papers.ActionInitialBound
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] 
variable {p ℓ β : ℝ} {x y z : E}
variable {K L α c w a b m δ J M d ρ r T e g ξ j df q ζ W D Jx Je : ℝ} {X Y P Z : E} {U : State}

namespace Radial

structure Terminal (ℓ β K L ρ c w q ζ W D Jx Je : ℝ) (U : State) : Prop where
  low : ℓ<1
  cp : 0<c
  lc : c<1
  ζp : 0<ζ
  ζl : ζ<1
  pp : 0<ρ
  pe : ρ<1
  ke : K*ρ=1
  ju : ζ*q=c
  mix : (1-ρ)*ζ=1-c
  cap : (1-c)*w=L*(1-β)*c
  total : c*W=L+ρ*(1-ρ)*D
  split : ζ*W=(1-ρ)*D
  first : U.r*c=ρ
  second : U.t=ρ
  sum : U.H=U.N+U.d
  ending : U.A*ρ-U.H*c=K*(L*(1-β)-(1-ρ))
  comp : (U.A-U.d)*ρ-U.N=K*(L*(β-ℓ)-ℓ*(1-ρ))
  fee : U.d=(1-ℓ)*(K-D)
  avg : U.T=U.G-W
  atom : Je=D-ζ*U.G
  charge : Jx=1-U.J+(1-ζ)*U.G-Je
  tilt : U.T≤ρ*U.G
  final_sign : 0≤Jx

namespace Terminal
variable (A : Terminal ℓ β K L ρ c w q ζ W D Jx Je U)
include A

lemma pos : 0≤Je := by
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr A.pe)
  rw [A.atom]
  linarith only [A.split,mul_le_mul_of_nonneg_left A.tilt A.ζp.le,
    congrArg (ζ*·) A.avg]

lemma xeq : U.A*ρ^2+1-ρ-U.H*c*ρ=L*(1-β) := by
  linear_combination ρ*A.ending+(L*(1-β)-(1-ρ))*A.ke

lemma yeq : U.A*ρ^2+1-ρ-U.N*ρ=L*(β-ℓ)+(1-ℓ)*(1-ρ)+U.d*ρ^2 := by
  linear_combination ρ*A.comp+(L*(β-ℓ)-ℓ*(1-ρ))*A.ke

lemma dr : U.d*ρ=(1-ℓ)*(1-ρ*D) := by
  linear_combination ρ*A.fee+(1-ℓ)*A.ke

lemma heq : ρ*U.H*(1-c)=2*L*(1-β)-(1-ℓ)*c*W := by
  linear_combination A.xeq-A.yeq+ρ*A.sum+(1-ρ)*A.dr+(1-ℓ)*A.total

lemma qeq : (1-c)*q=c*(1-ρ) := by
  linear_combination -q*A.mix+(1-ρ)*A.ju

lemma rc : (1-ℓ)*D*q^2+ρ*U.H*c=2*w := by
  apply mul_left_cancel₀ (sub_pos.mpr A.lc).ne'
  linear_combination c*A.heq-2*A.cap+(1-ℓ)*D*q*A.qeq-
    (1-ℓ)*q*c*A.split+(1-ℓ)*c*W*A.ju

lemma yc : D*ρ*q-U.T*c=Je*q := by
  linear_combination -c*A.avg+q*A.split+(U.G-W)*A.ju-q*A.atom

lemma xy : L*(β-ℓ)+(1-ℓ)*(1-ρ)+U.d*ρ^2+(1-ℓ)*(U.T*c-U.J)+L*(1-β)=
    (1-ℓ)*((1-ρ)*Je+Jx) := by
  linear_combination ρ*A.dr+(1-ℓ)*(c*A.avg-A.total+ρ*A.atom-A.charge+U.G*A.mix)
end Terminal
end Radial
end PL01.Family.PG.Action

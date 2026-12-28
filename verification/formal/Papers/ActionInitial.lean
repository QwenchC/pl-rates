import Papers.ActionFirst
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] 
variable {p ℓ β : ℝ} {x y z : E}
variable {K L α c w a b m δ J M d ρ r T e g ξ j df : ℝ} {X Y P Z : E} {U : State}

namespace Radial
structure Initial (ℓ β K L α c w J M : ℝ) (U : State) : Prop where
  ak : 0<K
  aa : 0<α
  ah : α≤c
  cp : c<1
  hp : β<1
  mn : 0≤M
  scale : L=K*α
  cap : (1-c)*w=L*(1-β)*c
  first : U.r*c=α
  second : U.t= -α
  sum : U.H=U.N+U.d
  start : U.H*c=K*(1-β)-(J+M)*α
  comp : U.N=α*J-K*(β-ℓ)
  main : U.A=K-M-J
  fee : U.d=K*(1-ℓ)-M
  dI : U.I=0
  dJ : U.J=0
  dG : (1-ℓ)*U.G=M*U.r
  dT : U.T= -α*U.G

namespace Initial
variable (L0 : Initial ℓ β K L α c w J M U)
include L0

lemma cpos : 0<c := L0.aa.trans_le L0.ah
lemma rpos : 0<U.r := pos_of_mul_pos_left (L0.first.trans_gt L0.aa) L0.cpos.le
lemma rle : U.r≤1 := le_of_mul_le_mul_right
  (by rw [L0.first,one_mul];exact L0.ah) L0.cpos

lemma wpos : 0<w := by
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr L0.cp.le)
  rw [L0.cap,L0.scale]
  exact mul_pos (mul_pos (mul_pos L0.ak L0.aa) (sub_pos.mpr L0.hp)) L0.cpos

lemma normal : (1+c)*α*J=(1-c)*K*(1-β)+M*(c-α) := by
  linear_combination L0.start-c*L0.sum-c*L0.comp-c*L0.fee

lemma bound : (K*(1-β))^2≤2*J*(K*α*(1-β)/2+w) := by
  have hk := L0.ak
  have h1 := sub_pos.mpr L0.hp
  have ha := mul_nonneg L0.mn (sub_nonneg.mpr L0.ah)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr L0.cp)
  have he := L0.cap
  rw [L0.scale] at he
  have hc := congrArg (fun v => K*(1-β)*v) L0.normal
  linarith only [hc,congrArg (fun v => J*v) he,mul_nonneg (mul_pos hk h1).le ha]

lemma cross (X Z : E) : 0≤J/2*‖Z‖^2+K*(1-β)*⟪X,Z⟫+(K*α*(1-β)/2+w)*‖X‖^2 :=
  cross_nonneg (mul_pos L0.ak (sub_pos.mpr L0.hp)) L0.bound
    (add_pos (half_pos (mul_pos (mul_pos L0.ak L0.aa) (sub_pos.mpr L0.hp))) L0.wpos) X Z
end Initial
end Radial
end PL01.Family.PG.Action

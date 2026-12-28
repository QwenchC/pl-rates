import Papers.ActionEndSplit
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β : ℝ} {x y z : E}
variable {K L α c w a b m δ J M d ρ r T e g ξ j df q ζ W D Jx Je : ℝ} {X Y P Z : E} {U : State}

namespace Radial
namespace Terminal
variable (A : Terminal ℓ β K L ρ c w q ζ W D Jx Je U)
variable (B : Model E p ℓ β)
include A

lemma collect (xx yy xy rr yr De Dx V : ℝ) :
    L*(1-β)*(xx/2)+(L*(β-ℓ)+(1-ℓ)*(1-ρ)+U.d*ρ^2)*(yy/2+xy)+U.H*c*ρ*(rr/2)-
    U.d*(De+(ρ^2*yy+2*ρ*q*yr+q^2*rr)/2) +
    (-L/2*((1-β)*xx-2*(1-β)*xy+(β-ℓ)*yy)-w*rr + V+
      (1-ℓ)*(U.T*(c*(xy-yr))-U.J*(xy-Dx)-U.G*((1-ζ)*Dx+ζ*De))) -
    (1-ℓ)*((Dx+yy/2)-K*(De+(ρ^2*yy+2*ρ*q*yr+q^2*rr)/2)) =
    V+(1-ℓ)*(Je*(De-Dx+(1-ρ)*xy+q*yr)+Jx*(xy-Dx)) := by
  linear_combination xy*A.xy + rr/2*A.rc + (1-ℓ)*yr*A.yc +
    (1-ℓ)*Dx*A.charge - (1-ℓ)*De*A.atom -
    (De+ρ*q*yr+q^2*rr/2)*A.fee + (1-ℓ)*ρ*yy/2*A.ke

lemma value_eq :
    B.value U (c • partner B ρ q) (mixDebt B ρ ζ)
      (debit0 (1-β) (β-ℓ) L w B.X B.Y (partner B ρ q)) (ρ • B.jump)+
      (1-ρ)/2*‖B.jump‖^2-(1-ℓ)*(psi B.sec B.jump-K*psi B.sec (ρ • B.jump)) =
    p*U.I*B.F 0+(1-ℓ)*(Je*B.inbound (ρ • B.jump)+Jx*B.credit) := by
  have e (z : E) : psi B.sec z=debt B.sec z+‖Q B.sec z‖^2/2 :=
    (sub_add_cancel _ _).symm
  have y : Q B.sec B.jump=B.Y := rfl
  have ey : ⟪c • partner B ρ q,B.Y⟫=c*(⟪B.X,B.Y⟫-⟪B.Y,B.X-partner B ρ q⟫) := by
    rw [real_inner_smul_left,inner_sub_right,real_inner_comm B.X B.Y,
      real_inner_comm (partner B ρ q) B.Y]
    ring
  rw [A.raw,A.xeq,A.yeq,Model.base,ey,e B.jump,e (ρ • B.jump),A.moment,y,
    A.incoming,Model.credit,mixDebt,debit0,norm_sub_rev (partner B ρ q) B.X]
  exact A.collect _ _ _ _ _ _ _ _

lemma result (hi : 1+p*U.I=L^2)
    (h : B.value U (c • partner B ρ q) (mixDebt B ρ ζ)
      (debit0 (1-β) (β-ℓ) L w B.X B.Y (partner B ρ q)) (ρ • B.jump)
      ≤K*(B.F (ρ • B.jump)-B.F 0)) :
    L^2*B.F 0≤B.F B.jump := by
  have hk := pos_of_mul_pos_left (show 0<K*ρ by rw [A.ke];norm_num) A.pp.le
  have hr := mul_le_mul_of_nonneg_left (B.radial ⟨A.pp.le,A.pe.le⟩) hk.le
  have hp := mul_nonneg (sub_nonneg.mpr A.low.le)
    (add_nonneg (mul_nonneg A.pos (B.inbound_nn (ρ • B.jump)))
      (mul_nonneg A.final_sign B.credit_nn'))
  have he := A.value_eq B
  rw [← hi]
  linarith only [h,hr,hp,he,
    congrArg (fun y => y*(B.F B.jump-B.F 0-(1-ρ)/2*‖B.jump‖^2+
      (1-ℓ)*psi B.sec B.jump)) A.ke]
end Terminal
end Radial
end PL01.Family.PG.Action

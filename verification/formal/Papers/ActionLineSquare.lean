import Papers.ActionLine
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] 
variable {p ℓ β : ℝ} {x y z : E}
variable {K L α c w a b m k σ Jx δ J M d ρ r T e g ξ j df : ℝ} {X Y P Z : E} {U : State}

namespace Line

namespace Terminal
variable (A : Terminal ℓ β L w m k σ M Jx U)
variable (B : Model E p ℓ β)
include A

set_option maxHeartbeats 800000 in
lemma raw (z : E) :
    B.value U B.X (debt B.sec B.jump) (debit (1-β) (β-ℓ) m k B.X B.Y) z+
    w/2*‖z-B.jump‖^2 =
      U.d/2*‖z-U.r • B.X‖^2 - U.d*psi B.sec z +
      (U.A+w-U.d)/2*‖z-U.r • B.X-U.t • B.Y‖^2 +
      L*(1-β)/2*‖B.X‖^2+L*(β-ℓ)/2*‖B.Y‖^2+
      (L*(β-ℓ)+U.d*U.r*U.t)*⟪B.X,B.Y⟫+
      B.base U B.X (debt B.sec B.jump) (debit (1-β) (β-ℓ) m k B.X B.Y) := by
  rw [Model.value,Model.extra,A.first,A.second,← A.end1,← A.end2,
    show z-B.jump=z-(B.X+B.Y) by rw [B.decomp]]
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm]
  ring

lemma outward_eq (z : E) :
    U.d/2*‖z-U.r • B.X‖^2-U.d*psi B.sec z =
    U.d/2*‖Q B.sec z-z+U.r • B.X‖^2+
    (1-ℓ)*(M*U.r*B.outward B.X (debt B.sec B.jump) z+
     M*(1-U.r)*B.outward 0 0 z-M*U.r*debt B.sec B.jump) := by
  rw [Model.outward,Model.outward,inner_zero_right,A.price]
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_right,real_inner_comm]
  ring
end Terminal
end Line
end PL01.Family.PG.Action

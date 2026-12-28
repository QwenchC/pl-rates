import Papers.ActionEnd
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

def partner (B : Model E p ℓ β) (ρ q : ℝ) :=
  B.X-q⁻¹ • (Q B.sec (ρ • B.jump)-ρ • B.Y)

def mixDebt (B : Model E p ℓ β) (ρ ζ : ℝ) :=
  (1-ζ)*debt B.sec B.jump+ζ*debt B.sec (ρ • B.jump)

lemma qp : 0<q := pos_of_mul_pos_right (A.ju.trans_gt A.cp) A.ζp.le

lemma projection : Q B.sec (ρ • B.jump)=ρ • B.Y+q • (B.X-partner B ρ q) := by
  rw [partner,sub_sub_cancel,smul_inv_smul₀ A.qp.ne',add_sub_cancel]

lemma split_p :
    (1-ζ) • B.X+ζ • B.sec.g (ρ • B.jump)=c • partner B ρ q := by
  have h : B.sec.g (ρ • B.jump)=ρ • (B.X+B.Y)-
      (ρ • B.Y+q • (B.X-partner B ρ q)) := by
    rw [← A.projection B,← B.decomp,Q,sub_sub_cancel]
  rw [h]
  have h1 := A.ju
  have h2 : 1-ζ+ζ*ρ-ζ*q=0 := by linarith only [A.mix,h1]
  calc
    _ = (1-ζ+ζ*ρ-ζ*q) • B.X+(ζ*q) • partner B ρ q := by module
    _ = _ := by rw [h2,h1,zero_smul,zero_add]

lemma edge : B.SplitEdge (c • partner B ρ q) (mixDebt B ρ ζ) := by
  rw [← A.split_p B]
  exact B.blend ⟨A.ζp.le,A.ζl.le⟩ _

lemma incoming : B.inbound (ρ • B.jump)=debt B.sec (ρ • B.jump)-debt B.sec B.jump+
    (1-ρ)*⟪B.X,B.Y⟫+q*⟪B.Y,B.X-partner B ρ q⟫ := by
  have h : B.sec.g (ρ • B.jump)=ρ • (B.X+B.Y)-
      (ρ • B.Y+q • (B.X-partner B ρ q)) := by
    rw [← A.projection B,← B.decomp,Q,sub_sub_cancel]
  rw [B.inbound_eq,h]
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_comm]
  ring

lemma moment : ‖Q B.sec (ρ • B.jump)‖^2=ρ^2*‖B.Y‖^2+
    2*ρ*q*⟪B.Y,B.X-partner B ρ q⟫+q^2*‖B.X-partner B ρ q‖^2 := by
  rw [A.projection B,norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,
    real_inner_smul_right,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos A.qp,abs_of_pos A.pp]
  ring

lemma raw (P : E) (df c0 : ℝ) :
    B.value U (c • P) df c0 (ρ • B.jump)+(1-ρ)/2*‖B.jump‖^2=
    (U.A*ρ^2+1-ρ-U.H*c*ρ)*(‖B.X‖^2/2) +
    (U.A*ρ^2+1-ρ-U.N*ρ)*(‖B.Y‖^2/2+⟪B.X,B.Y⟫) +
    U.H*c*ρ*(‖B.X-P‖^2/2)-U.d*psi B.sec (ρ • B.jump) + B.base U (c • P) df c0 := by
  rw [Model.value,Model.extra,A.second,B.decomp]
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,abs_of_pos A.pp,abs_of_pos A.cp,
    norm_add_sq_real,norm_sub_sq_real,inner_add_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm]
  linear_combination (U.H*c*‖P‖^2/2)*A.first
end Terminal
end Radial
end PL01.Family.PG.Action

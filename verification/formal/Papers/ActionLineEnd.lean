import Papers.ActionLineSquare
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

lemma constant :
    L*(1-β)/2*‖B.X‖^2+L*(β-ℓ)/2*‖B.Y‖^2+
    (L*(β-ℓ)+U.d*U.r*U.t)*⟪B.X,B.Y⟫+
    B.base U B.X (debt B.sec B.jump) (debit (1-β) (β-ℓ) m k B.X B.Y)
    -(1-ℓ)*M*U.r*debt B.sec B.jump =
    p*U.I*B.F 0+σ/2*‖B.g0‖^2+
    (1-ℓ)*(σ*(1-β)*debt B.sec B.jump+Jx*B.credit) := by
  rw [Model.base,debit,B.slope,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs,Model.credit]
  linear_combination ((1-β)/2*‖B.X‖^2)*A.bal1+((β-ℓ)/2*‖B.Y‖^2)*A.bal2+
    ⟪B.X,B.Y⟫*A.xy+(1-ℓ)*debt B.sec B.jump*A.charge

lemma bound (z : E) :
    p*U.I*B.F 0+σ/2*‖B.g0‖^2 ≤
    B.value U B.X (debt B.sec B.jump) (debit (1-β) (β-ℓ) m k B.X B.Y) z+
    w/2*‖z-B.jump‖^2 := by
  have δ := sub_nonneg.mpr (A.low.trans A.hi).le
  have h1 := mul_nonneg (div_nonneg A.pos zero_le_two) (sq_nonneg ‖Q B.sec z-z+U.r • B.X‖)
  have h2 := mul_nonneg (div_nonneg A.rem zero_le_two) (sq_nonneg ‖z-U.r • B.X-U.t • B.Y‖)
  have h3 := mul_nonneg δ (add_nonneg
    (mul_nonneg (mul_nonneg A.mn A.sp.le) (B.direct.valid z))
    (mul_nonneg (mul_nonneg A.mn (sub_nonneg.mpr A.se.le)) (B.end_nn z)))
  have h4 := mul_nonneg δ (add_nonneg
    (mul_nonneg (mul_nonneg A.sn (sub_nonneg.mpr A.hi.le)) (debt_nn B.sec B.jump))
    (mul_nonneg A.final_sign B.credit_nn'))
  rw [A.raw,A.outward_eq]
  linarith only [h1,h2,h3,h4,A.constant B]
end Terminal
end Line
end PL01.Family.PG.Action

import Papers.DahliaUnits
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Physical
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

open Oracle Slate
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {L μ z H h b δ : ℝ} {f : E → ℝ} {g : E → E} {x₀ : E}

/-- Two-query policy applied to the actual observed gradients. -/
def execute (g : E → E) (L : ℝ) (x₀ : E) (h b δ : ℝ) :=
  let x₁ := x₀-h • (L⁻¹ • g x₀)
  x₁-b • (L⁻¹ • g x₁)-δ • (L⁻¹ • g x₀)

namespace Class
variable (B : Class f g L μ z) (hL : 0<L)
lemma execute_eq (x₀ : E) (h b δ : ℝ) :
    Decimals.result (B.atOrigin hL x₀) h b δ+x₀=execute g L x₀ h b δ := by
  simp only [Decimals.result,Decimals.second,atOrigin,center,Objective.normalize,zero_add,execute]
  rw [show -h • (L⁻¹ • g x₀)+x₀=x₀-h • (L⁻¹ • g x₀) by module]
  module

lemma gap (x₀ : E) (h b δ : ℝ) : f (execute g L x₀ h b δ)-z=
    L*(B.atOrigin hL x₀).f (Decimals.result (B.atOrigin hL x₀) h b δ) := by
  rw [← B.execute_eq hL x₀ h b δ]
  simp only [atOrigin,center,Objective.normalize,mul_inv_cancel_left₀ hL.ne']

lemma initial (x₀ : E) : f x₀-z=L*(B.atOrigin hL x₀).f 0 := by
  simp only [atOrigin,center,Objective.normalize,zero_add,mul_inv_cancel_left₀ hL.ne']

lemma transfer {q : ℝ} (hs : (B.atOrigin hL x₀).f (Decimals.result (B.atOrigin hL x₀) h b δ)
    ≤ q*(B.atOrigin hL x₀).f 0) :
    f (execute g L x₀ h b δ)-z ≤ q*(f x₀-z) := by
  rw [B.gap hL x₀ h b δ,B.initial hL x₀,mul_left_comm q]
  exact mul_le_mul_of_nonneg_left hs hL.le

include B
theorem upper (hp : 0<μ) (hu : μ<L) (x₀ : E) :
    f (execute g L x₀ (firstStep (μ/L)) (nextStep (μ/L)) (retained (μ/L)))-z ≤
      objective (μ/L)*(f x₀-z) := by
  have hd := hp.trans hu
  have hi := param hp hu
  have h := (deterministic.{u} hi.1 hi.2).2.2.2.1 E _ (B.valid hd x₀)
  rw [Decimals.policy_eq] at h
  exact B.transfer hd h

theorem rounded (hp : 0<μ) (hu : μ<L) (x₀ : E) (h' b' δ' : ℝ) :
    f (execute g L x₀ h' b' δ')-z ≤
      (√(objective (μ/L))+Decimals.budget (firstStep (μ/L)) (nextStep (μ/L))
        (retained (μ/L)) h' b' δ')^2*(f x₀-z) :=
  B.transfer (hp.trans hu) (Decimals.rounded (B.valid (hp.trans hu) x₀) (param hp hu) h' b' δ')

theorem printed (hp : 0<μ) (hu : μ<L) (x₀ : E) {m n d q : ℕ}
    (hr : Decimals.Printed (Decimals.numbers (μ/L)) m n d q) :
    f (execute g L x₀ ((m:ℝ)/10^6) ((n:ℝ)/10^6) ((d:ℝ)/10^6))-z ≤
      Decimals.printedBound m n q*(f x₀-z) :=
  B.transfer (hp.trans hu) (Decimals.implementation (B.valid (hp.trans hu) x₀) (param hp hu) hr)
end Class

end PL01.Family.TwoQuery.Physical

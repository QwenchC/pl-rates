import Papers.ModeDerivatives
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}
namespace At
variable (B : P.At p ℓ c C t) (S : P.Signs A ℓ c t)

include B
lemma step (A : Ledger) :
    P.ds t/c=(P.u t+P.l t/P.K t*P.adj A ℓ c t)*(P.s t/c)-P.l t/P.K t*P.first A ℓ c t := by
  have e := identity B.gap A ℓ
  rw [X] at e
  rw [Modes.ds]
  have := B.pk
  have := B.cp
  field_simp
  linear_combination -P.l t*e

lemma tilt (A : Ledger) :
    P.dt t=(P.u t+P.l t/P.K t*P.adj A ℓ c t)*P.t t-
      P.l t/P.K t*(P.second A ℓ c t+fee A ℓ t*P.t t) := by
  rw [Modes.dt,second,Y]
  have := B.pk
  field_simp
  ring

include S
lemma ks :
    deriv (P.adj A ℓ c) t*(P.s t/c)+P.adj A ℓ c t*(P.ds t/c)-deriv (P.first A ℓ c) t=
      P.w t*(P.s t/c)-P.u t*(P.adj A ℓ c t*(P.s t/c)-P.first A ℓ c t) := by
  have := B.cp
  field_simp
  linear_combination B.xd S+P.u t*(identity B.gap A ℓ)

lemma kt :
    (deriv (P.adj A ℓ c) t-(1-ℓ)*(A.J t-A.G t-A.D t-P.w t))*P.t t+
      (P.adj A ℓ c t-fee A ℓ t)*P.dt t-deriv (P.second A ℓ c) t=
      (1-(1-ℓ))*P.w t*P.t t-P.u t*
        ((P.adj A ℓ c t-fee A ℓ t)*P.t t-P.second A ℓ c t) := by
  have e : (P.adj A ℓ c t-fee A ℓ t)*P.t t-P.second A ℓ c t=P.Y t := sub_sub_cancel _ _
  rw [e,sub_sub_cancel]
  exact B.yd S

lemma out : (1-P.s t/c)*((1-ℓ)*A.G t) =
    (1-ℓ)*P.w t*(P.s t/c)-fee A ℓ t*(P.ds t/c)+(P.s t/c)*((1-ℓ)*A.D t) := by
  have := B.cp
  rw [fee]
  field_simp
  linear_combination (1-ℓ)*S.rev

omit B in
lemma into : (1-P.t t)*((1-ℓ)*A.J t) =
    fee A ℓ t*P.dt t-(1-ℓ)*P.w t*P.t t := by
  rw [fee]
  linear_combination (1-ℓ)*S.price
end At
end Modes
end PL01.Family.PG.Action

import Papers.ModeStep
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

include B S
lemma ps (hl : ℓ<1) :
    ((1-ℓ)*A.D t)/(1-P.t t) ≤
      (1-ℓ)*A.J t+(1-ℓ)*A.G t+(1-ℓ)*A.D t-P.l t/P.K t*(fee A ℓ t)^2 := by
  have h1 := sub_pos.mpr hl
  have h2 := sub_pos.mpr B.room
  have h3 := B.pk
  have h4 := B.pl
  have h5 := B.pos
  have e := S.ps
  rw [fee]
  field_simp at e ⊢
  linear_combination e

lemma balances (hl : ℓ<1) :
    Local (P.state A ℓ c t) (P.diff A ℓ c t) (P.charge A ℓ t) := by
  have h := (sub_pos.mpr hl).le
  refine ⟨rfl,B.dsum S,B.step A,B.tilt A,B.ks S,B.kt S,?_,B.out S,into S,
    (lt_div_iff₀' B.cp).mpr B.gap,B.room,B.ps S hl,
    mul_nonneg h S.g,mul_nonneg h S.j,mul_nonneg h S.d⟩
  simp only [diff,charge]
  ring

lemma rule (hl : ℓ<1) : Rule ℓ (P.K t) (P.l t) (P.u t)
    (P.state A ℓ c t) (P.diff A ℓ c t) (P.charge A ℓ t) := by
  refine ⟨B.balances S hl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,B.pl,B.pk⟩
  simp only [diff,state,charge]
  ring

end At

theorem chart (hl : ℓ<1) (hc : 0≤C)
    (h : ∀ t∈Icc a b, P.At p ℓ c C t ∧ P.Signs A ℓ c t ∧ P.Totals A t) :
    Chart p ℓ a b (P.state A ℓ c) P.K P.l P.u C := by
  refine ⟨hc,fun t ht => (h t ht).1.cl.continuousWithinAt,
    fun t ht => (h t ht).1.cu.continuousWithinAt,fun t ht => (h t ht).1.dk,
    fun t ht => ⟨div_pos (h t ht).1.pos (h t ht).1.cp,(h t ht).1.pu⟩,?_⟩
  intro t ht
  obtain ⟨B,S,T⟩ := h t ht
  refine ⟨_,_,B.changes S T,B.rule S hl,?_,?_⟩
  · change P.l t≤C*(P.s t/c)
    rw [← mul_div_assoc,le_div_iff₀ B.cp]
    exact B.finite
  change P.ds t/c ≤ (P.u t+ℓ*P.l t)*(P.s t/c)+C*(P.s t/c)
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right B.rise B.cp.le
end Modes
end PL01.Family.PG.Action

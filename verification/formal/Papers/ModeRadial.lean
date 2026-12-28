import Papers.ModeRadEnd
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}

namespace RadEnd
variable (H : P.RadEnd A ℓ β L ρ c b)
include H

lemma endpoint {w : ℝ} (hw : (1-c)*w=L*(1-β)*c) :
    Radial.Terminal ℓ β (P.K b) L ρ c w (c/P.split A L ρ b)
      (P.split A L ρ b) (P.mass A L ρ b) (P.tail A b) (P.cx A b)
      (P.tail A b-P.split A L ρ b*A.R b) (P.state A ℓ c b) := by
  refine ⟨H.low,H.cp,H.small,H.zp,H.zl,H.pp,H.pe,H.ke,mul_div_cancel₀ _ H.zp.ne',
    H.mix,hw,H.split,H.extra,(div_mul_cancel₀ _ H.cp.ne').trans H.first,H.next,rfl,
    ?_,?_,?_,?_,rfl,?_,H.tilt,H.final⟩
  · have hg : c*P.t b<P.s b := by
      rw [H.next,H.first]
      exact mul_lt_of_lt_one_left H.pp H.small
    have he := At.identity hg A ℓ
    rw [H.first,X,H.xend] at he
    simp only [state]
    linear_combination he
  · simp only [state,second,Y,H.next,H.yend]
    ring
  · simp only [state,fee,tail]
    ring
  · simp only [state]
    linear_combination -H.total
  simp only [state,cx]
  ring

end RadEnd

theorem radial (hab : a≤b) (hc : 0≤C) (hl : -1≤ℓ)
    (ha : P.RadStart A ℓ β L α c a) (hb : P.RadEnd A ℓ β L ρ c b)
    (h : ∀ t∈Icc a b,P.At p ℓ c C t ∧ P.Signs A ℓ c t ∧ P.Totals A t)
    (hi : 1+p*P.I b=L^2) : Transfer.Upper p ℓ β (1/L) := by
  have hw : (1-c)*(L*(1-β)*c/(1-c))=L*(1-β)*c :=
    mul_div_cancel₀ _ (sub_pos.mpr hb.small).ne'
  exact Radial.upper (chart hb.low hc h) (ha.endpoint hw) (hb.endpoint hw) hab hi hl
end Modes
end PL01.Family.PG.Action

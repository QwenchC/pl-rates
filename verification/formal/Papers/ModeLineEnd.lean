import Papers.ModeLimit
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}

def lineCharge (P : Modes) (A : Ledger) (β σ b : ℝ) :=
  σ*(1-β)+A.R b+A.M b*P.s b-A.W b

structure LineEnd (P : Modes) (A : Ledger) (p ℓ β L m k σ w b : ℝ) : Prop where
  low : ℓ<β
  hi : β<1
  lp : 0<L
  mn : 0≤A.M b
  sn : 0≤σ
  sp : 0<P.s b
  se : P.s b<1
  gap : P.t b<P.s b
  xend : P.X b=L*(1-β)
  yend : P.Y b=L*(β-ℓ)
  end1 : w*(1-P.s b)=L*(1-β)
  end2 : w*(1-P.t b)=L*(β-ℓ)
  bal1 : L=k+σ*(1-β)
  bal2 : L=m*k+σ*(β-ℓ)
  total : A.R b-A.T b=k-A.M b*P.s b*(1-P.t b)
  final : 0≤P.lineCharge A β σ b
  rate : ∃ r : ℝ,0<r ∧ 0<ℓ+r ∧ w=r+p ∧ P.K b*r=w

namespace LineEnd
variable {w : ℝ} (H : P.LineEnd A p ℓ β L m k σ w b)
include H
lemma endpoint : Line.Terminal ℓ β L w m k σ (A.M b)
    (P.lineCharge A β σ b) (P.state A ℓ 1 b) := by
  have he := At.identity (show 1*P.t b<P.s b by rw [one_mul];exact H.gap) A ℓ
  rw [H.xend] at he
  constructor <;> try simp only [state,div_one]
  · exact H.low
  · exact H.hi
  · exact H.mn
  · exact H.sn
  · exact H.sp
  · exact H.se
  · exact H.gap
  · rfl
  · linear_combination -he+H.end1
  · rw [second,H.yend]
    linear_combination H.end2
  · exact H.end1
  · exact H.end2
  · exact H.bal1
  · exact H.bal2
  · rfl
  · linear_combination -H.total
  · rfl
  exact H.final
end LineEnd

theorem line {w : ℝ} (hab : a<b) (hc : 0≤C) (hl : -1≤ℓ)
    (ha : P.LineStart A ℓ β m k a) (hb : P.LineEnd A p ℓ β L m k σ w b)
    (h : ∀ t∈Ioc a b,P.At p ℓ 1 C t ∧ P.Signs A ℓ 1 t ∧ P.Totals A t)
    (hi : P.K b+p*(P.I b+σ)=L^2) : Transfer.Upper p ℓ β (1/L) := by
  obtain ⟨r,hr,hrl,he,hw⟩ := hb.rate
  exact Line.upper (fun _ hs => chart (hb.low.trans hb.hi) hc
    (fun _ ht => h _ ⟨hs.1.trans_le ht.1,ht.2⟩))
    ha.init hb.endpoint hab hr hrl he hw hi hl hb.lp
end Modes
end PL01.Family.PG.Action

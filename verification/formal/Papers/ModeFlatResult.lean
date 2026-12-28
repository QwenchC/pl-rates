import Papers.ModeFlatPay
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}

def FlatBudget (P : Modes) (A : Ledger) (a b k : ℝ) :=
  (∀ t∈Ioc a b, A.D t=0) ∨ P.Cap A a b k

variable {w : ℝ}
namespace Flat
variable (B : P.Flat A p ℓ β L m k σ w C a b)
include B

theorem result (T : P.FlatTotals A a b) (H : P.FlatBudget A a b k) :
    Transfer.Upper p ℓ β (1/L) := by
  have e : 0≤P.lineCharge A β σ b := Or.elim H (B.lowSign T) (B.highSign T)
  exact line B.hab B.zero B.hl (B.start T) (w:=w) (σ:=σ)
    ⟨B.low,B.hi,B.lp,B.paid,B.sn,B.sp,B.se,B.gap,B.xend,B.yend,B.end1,B.end2,
     B.bal1,B.bal2,B.total T,e,B.rate⟩
    (fun t ht => ⟨(B.all t ht).1,(B.all t ht).2,T.all t ht⟩) B.energy

lemma replace (u v r : ℝ → ℝ) :
    P.Flat (update A u v r) p ℓ β L m k σ w C a b :=
  ⟨B.hab,B.zero,B.hl,B.low,B.hi,B.lp,B.mp,B.sn,B.paid,B.fee,B.sp,B.se,B.gap,
    B.xend,B.yend,B.end1,B.end2,B.bal1,B.bal2,B.last,B.scale,B.rate,B.energy,
    fun t ht => ⟨(B.all t ht).1,by
      obtain ⟨i,j,k,m,n,f,g⟩ := (B.all t ht).2
      exact ⟨i,j,k,m,n,f,g⟩⟩,B.st,B.tt,B.tx,B.ty,B.ratio,B.mass,B.price,B.i,B.box⟩

theorem upper (H : P.FlatBudget A a b k) (R : P.Regular A a b) :
    Transfer.Upper p ℓ β (1/L) := by
  obtain ⟨u,v,r,hu,hv,hr,h⟩ := R.make B.hab 0 0
  have ha := h a (left_mem_Icc.mpr B.hab.le)
  apply (B.replace u v r).result _ H
  exact ⟨hu ▸ ha.dg.continuousAt.continuousWithinAt,
    hv ▸ ha.dj.continuousAt.continuousWithinAt,
    hr ▸ ha.dt.continuousAt.continuousWithinAt,fun t ht => h _ (Ioc_subset_Icc_self ht)⟩
end Flat
end Modes
end PL01.Family.PG.Action

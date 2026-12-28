import Papers.ModeRoundPay
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}

def RoundBudget (P : Modes) (A : Ledger) (L ρ a b : ℝ) :=
  (∀ t∈Ioc a b, A.D t=0) ∨
  (A.M a≤P.K a ∧ P.Cap A a b (L-(1-ρ)*P.tail A b))

namespace Round
variable (B : P.Round A p ℓ β L α ρ c C a b)
include B

theorem result (T : P.RoundTotals A α c a b) (H : P.RoundBudget A L ρ a b) :
    Transfer.Upper p ℓ β (1/L) := by
  have e : A.M a≤P.K a ∧ 0≤P.cx A b := by
    rcases H with h|⟨h,h'⟩
    · exact B.lowSigns T h
    exact ⟨h,B.highSigns T h h'⟩
  exact radial B.hab.le B.zero B.low
    (P:=P) (A:=A) (α:=α) (ρ:=ρ) (c:=c)
    ⟨(B.all a (left_mem_Icc.mpr B.hab.le)).1.pk,B.ap,B.al,B.cp,B.hi,B.lt,
     e.1,B.scale,B.init,B.next,B.dx,B.dy,B.start,T.ga,T.ja,T.ta⟩
    ⟨B.lt,B.lp,B.pp,B.pe,B.paid,B.split,B.ke,B.first,B.last,B.xend,
     B.yend,B.total T,B.tilt T e.1,e.2⟩
    (fun t ht => ⟨(B.all t ht).1,(B.all t ht).2,T.all t ht⟩) B.energy

lemma replace (u v w : ℝ → ℝ) :
    P.Round (update A u v w) p ℓ β L α ρ c C a b :=
  ⟨B.hab,B.zero,B.low,B.lt,B.hi,B.lp,B.ap,B.al,B.pp,B.pe,B.pc,B.cp,B.paid,
    B.split,B.scale,B.stop,B.init,B.next,B.dx,B.dy,B.start,B.ke,B.first,B.last,
    B.xend,B.yend,B.box,B.energy,fun t ht => ⟨(B.all t ht).1,by
      obtain ⟨i,j,k,m,n,f,g⟩ := (B.all t ht).2
      exact ⟨i,j,k,m,n,f,g⟩⟩,B.bound⟩

theorem upper (H : P.RoundBudget A L ρ a b) (R : P.Regular A a b) :
    Transfer.Upper p ℓ β (1/L) := by
  obtain ⟨u,v,w,hu,hv,hw,h⟩ := R.make B.hab (P.startAtom A c a) (-α*P.startAtom A c a)
  apply (B.replace u v w).result ⟨hu,hv,by rw [← hu] at hw;exact hw,h⟩
  exact H
end Round
end Modes
end PL01.Family.PG.Action

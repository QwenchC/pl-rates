import Papers.ModeSigns
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}
def startAtom (P : Modes) (A : Ledger) (c a : ℝ) := (P.K a-A.M a)*(P.s a/c)
def deposit (P : Modes) (A : Ledger) (ℓ c a : ℝ) :=
  P.K a-(1-ℓ)*(P.K a-A.M a)-P.adj A ℓ c a

structure RadStart (P : Modes) (A : Ledger) (ℓ β L α c a : ℝ) : Prop where
  kp : 0<P.K a
  ap : 0<α
  al : α<c
  cp : c<1
  hi : β<1
  low : ℓ<1
  fee : A.M a≤P.K a
  scale : L=P.K a*α
  init : P.s a=α
  next : P.t a= -α
  dx : P.x a=α-(1-β)
  dy : P.y a=β-ℓ-ℓ*α
  start : P.I a=0
  ga : A.R a=P.startAtom A c a
  ja : A.W a=0
  ta : A.T a= -α*A.R a

namespace RadStart
variable (H : P.RadStart A ℓ β L α c a)
include H
lemma endpoint {w : ℝ} (hw : (1-c)*w=L*(1-β)*c) :
    Radial.Initial ℓ β (P.K a) L α c w (P.deposit A ℓ c a)
      ((1-ℓ)*(P.K a-A.M a)) (P.state A ℓ c a) := by
  have hc := H.ap.trans H.al
  have e : c*P.t a<P.s a := by
    rw [H.init,H.next,mul_neg]
    exact (neg_neg_of_pos (mul_pos hc H.ap)).trans H.ap
  have e1 := At.identity e A ℓ
  rw [H.init,X,H.dx] at e1
  refine ⟨H.kp,H.ap,H.al.le,H.cp,H.hi,
    mul_nonneg ?_ (sub_nonneg.mpr H.fee),H.scale,hw,?_,H.next,rfl,?_,?_,?_,?_,
    H.start,H.ja,?_,H.ta⟩
  · have hh : ℓ<1 := by exact H.low
    exact sub_nonneg.mpr hh.le
  · exact (div_mul_cancel₀ _ hc.ne').trans H.init
  · simp only [state,deposit]
    linear_combination -e1
  · simp only [state,second,Y,H.dy,H.next,deposit,Modes.fee]
    ring
  · simp only [state,deposit]
    ring
  · simp only [state,Modes.fee]
    ring
  simp only [state,H.ga,startAtom]
  ring
end RadStart
end Modes
end PL01.Family.PG.Action

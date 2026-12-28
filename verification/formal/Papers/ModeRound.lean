import Papers.ModePrimitives
import Papers.ModeBalance
import Papers.ModeRadial
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}

structure Round (P : Modes) (A : Ledger) (p ℓ β L α ρ c C a b : ℝ) : Prop where
  hab : a<b
  zero : 0≤C
  low : -1≤ℓ
  lt : ℓ<1
  hi : β<1
  lp : 0<L
  ap : 0<α
  al : α<c
  pp : 0<ρ
  pe : ρ<1
  pc : ρ<c
  cp : c<1
  paid : A.M b<P.K b
  split : c*P.mass A L ρ b=L+ρ*(1-ρ)*P.tail A b
  scale : L=P.K a*α
  stop : L*α=1-ρ
  init : P.s a=α
  next : P.t a= -α
  dx : P.x a=α-(1-β)
  dy : P.y a=β-ℓ-ℓ*α
  start : P.I a=0
  ke : P.K b*ρ=1
  first : P.s b=ρ
  last : P.t b=ρ
  xend : P.x b=L*(1-β)-(1-ρ)
  yend : P.y b=L*(β-ℓ)-ℓ*(1-ρ)
  box : P.box a=P.box b
  energy : 1+p*P.I b=L^2
  all : ∀ t∈Icc a b,P.At p ℓ c C t ∧ P.Signs A ℓ c t
  bound : ∀ t∈Icc a b,P.t t≤ρ

structure RoundTotals (P : Modes) (A : Ledger) (α c a b : ℝ) : Prop where
  ga : A.R a=P.startAtom A c a
  ja : A.W a=0
  ta : A.T a= -α*A.R a
  all : ∀ t∈Icc a b,P.Totals A t

namespace Round
variable (B : P.Round A p ℓ β L α ρ c C a b) (T : P.RoundTotals A α c a b)
include B T

lemma ga : c*A.R a=(P.K a-A.M a)*α := by
  rw [T.ga,startAtom,B.init,mul_left_comm,mul_div_cancel₀ _ (B.ap.trans B.al).ne']

lemma total : A.R b-A.T b=P.mass A L ρ b := by
  have h (t : ℝ) (ht : t∈Icc a b) : HasDerivAt (P.lock A c) 0 t :=
    (B.all t ht).1.lock_d (B.all t ht).2 (T.all t ht)
  have e := same B.hab (h a (left_mem_Icc.mpr B.hab.le)).continuousAt.continuousWithinAt
    (fun t ht => h t (Ioc_subset_Icc_self ht))
  simp only [lock,T.ta,B.first,B.last,B.init,B.next,B.box] at e
  have hs := B.split
  unfold mass tail at hs ⊢
  apply mul_left_cancel₀ (B.ap.trans B.al).ne'
  linear_combination e+(1+α)*(B.ga T) - (1+α)*B.scale +
    B.stop-(1-ρ)*B.ke-hs

lemma atom_nonneg (hp : A.M a≤P.K a) : 0≤A.R a := by
  rw [T.ga,startAtom,B.init]
  exact mul_nonneg (sub_nonneg.mpr hp) (div_nonneg B.ap.le (B.ap.trans B.al).le)
lemma tilt (hp : A.M a≤P.K a) : A.T b≤ρ*A.R b := by
  have h (t : ℝ) (ht : t∈Icc a b) :
      HasDerivAt (fun y => ρ*A.R y-A.T y) (ρ*A.G t-P.t t*A.G t) t :=
    ((T.all t ht).dg.const_mul ρ).sub (T.all t ht).dt
  have e := from_right B.hab (h a (left_mem_Icc.mpr B.hab.le)).continuousAt.continuousWithinAt
    (fun t ht => ⟨_,h t (Ioc_subset_Icc_self ht),sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right (B.bound t (Ioc_subset_Icc_self ht))
        (B.all t (Ioc_subset_Icc_self ht)).2.g)⟩)
  have q := mul_nonneg (add_pos B.pp B.ap).le (B.atom_nonneg T hp)
  linarith only [T.ta,e,q]
end Round
end Modes
end PL01.Family.PG.Action

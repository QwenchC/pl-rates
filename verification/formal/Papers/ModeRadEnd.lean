import Papers.ModeStart
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}

def tail (P : Modes) (A : Ledger) (b : ℝ) := P.K b-A.M b
def mass (P : Modes) (A : Ledger) (L ρ b : ℝ) := L+(1-ρ)*P.tail A b
def split (P : Modes) (A : Ledger) (L ρ b : ℝ) := (1-ρ)*P.tail A b/P.mass A L ρ b
def cx (P : Modes) (A : Ledger) (b : ℝ) := 1-A.W b+A.R b-P.tail A b

structure RadEnd (P : Modes) (A : Ledger) (ℓ β L ρ c b : ℝ) : Prop where
  low : ℓ<1
  lp : 0<L
  pp : 0<ρ
  pe : ρ<1
  paid : A.M b<P.K b
  split : c*P.mass A L ρ b=L+ρ*(1-ρ)*P.tail A b
  ke : P.K b*ρ=1
  first : P.s b=ρ
  next : P.t b=ρ
  xend : P.x b=L*(1-β)-(1-ρ)
  yend : P.y b=L*(β-ℓ)-ℓ*(1-ρ)
  total : A.R b-A.T b=P.mass A L ρ b
  tilt : A.T b≤ρ*A.R b
  final : 0≤P.cx A b

namespace RadEnd
variable (H : P.RadEnd A ℓ β L ρ c b)
include H
lemma ep : 0<P.tail A b := sub_pos.mpr H.paid
lemma wp : 0<P.mass A L ρ b := add_pos H.lp (mul_pos (sub_pos.mpr H.pe) H.ep)
lemma cp : 0<c := pos_of_mul_pos_left (H.split.trans_gt
    (add_pos H.lp (mul_pos (mul_pos H.pp (sub_pos.mpr H.pe)) H.ep))) H.wp.le
lemma zp : 0<P.split A L ρ b := div_pos (mul_pos (sub_pos.mpr H.pe) H.ep) H.wp
lemma zl : P.split A L ρ b<1 :=
  (div_lt_iff₀ H.wp).mpr (by rw [one_mul,mass];linarith only [H.lp])
lemma extra : P.split A L ρ b*P.mass A L ρ b=(1-ρ)*P.tail A b :=
  div_mul_cancel₀ _ H.wp.ne'
lemma mix : (1-ρ)*P.split A L ρ b=1-c := by
  apply mul_right_cancel₀ H.wp.ne'
  have e := H.split
  have h := H.extra
  rw [mass] at e h ⊢
  linear_combination (1-ρ)*h+e
lemma small : c<1 := sub_pos.mp (H.mix ▸ mul_pos (sub_pos.mpr H.pe) H.zp)
lemma gap : ρ<c := by
  have hh := mul_lt_mul_of_pos_left H.zl (sub_pos.mpr H.pe)
  linarith only [hh,H.mix]

end RadEnd
end Modes
end PL01.Family.PG.Action

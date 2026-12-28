import Papers.ElmRebate
import Papers.CedarAReal
import Papers.CedarGReal
import Papers.CedarBReal
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
namespace Alpha.Data
variable (Y : Data)

def κ := √(Y.alpha^2-Y.k^2)
def g (off : Bool) := if off then (0:ℝ) else Y.y/Y.k
def γ := Y.x*Y.o/Y.t
def q := Y.r2/2-Y.J2
def inv (off : Bool) := Y.g off*Y.s/Y.z+Y.γ/Y.C
def qU (off : Bool) := if off then 1-Y.x else Y.y/Y.k*Y.L*Y.alpha
def row (off : Bool) : Chart where
  a := Y.e^2
  x := Y.x
  B := Y.B
  C := Y.C
  y := Y.y
  b := Y.b
  z := Y.z
  k := Y.k
  o := Y.o
  W := Y.W
  w := Y.w
  t := Y.t
  l := Y.l
  r2 := Y.r2
  R2 := Y.R2
  S := Y.S
  d := Y.d
  q := Y.q
  γ := Y.γ
  α := Y.alpha
  β := Y.beta
  τ := Y.tau
  s := if off then Y.κ else Y.s
  L := if off then Y.alpha else Y.L
  g := Y.g off
  j := 0
  inv := Y.inv off
  qU := Y.qU off

structure Good : Prop where
  pos : 0<Y.e
  x0 : 0<Y.x
  xB : Y.x<Y.B
  B1 : Y.B<1
  C : 0<Y.C
  S : 0<Y.S
  alpha : 0<Y.alpha
  beta : 0<Y.beta
  t : 0<Y.t
  tau : Y.t<Y.tau
  l : Y.beta≤Y.l
  s : 0≤Y.s
  head : Y.s<1/Y.z
  d : 0<Y.d
end Alpha.Data
namespace Alpha.Data.Good
variable {Y : Data} (H : Y.Good)
include H

lemma B : 0<Y.B := H.x0.trans H.xB
lemma xs : Y.x<1 := H.xB.trans H.B1
lemma side : Y.x*Y.x<Y.B := (mul_lt_of_lt_one_right H.x0 H.xs).trans H.xB
lemma b : 0<Y.b := Real.sqrt_pos.mpr H.B
lemma y : 0<Y.y := Real.sqrt_pos.mpr (sub_pos.mpr H.side)
lemma z : 0<Y.z := Real.sqrt_pos.mpr H.C
lemma b2 : Y.b^2=Y.B := sq_sqrt H.B.le
lemma y2 : Y.y^2=Y.B-Y.x^2 := by rw [Data.y,sq_sqrt (sub_pos.mpr H.side).le,sq]
lemma z2 : Y.z^2=Y.C := sq_sqrt H.C.le
lemma cent : Y.x+Y.y*Y.k=1 := by rw [k,mul_div_cancel₀ _ H.y.ne'];ring
lemma k : 0<Y.k := div_pos (sub_pos.mpr H.xs) H.y
lemma o : 0<Y.o := div_pos H.y H.b
lemma angle : Y.x/Y.B+Y.tau*Y.o=1 := by rw [Data.tau,div_mul_cancel₀ _ H.o.ne'];ring
lemma w : 0<Y.w := one_div_pos.mpr (Real.sqrt_pos.mpr (add_pos (one_div_pos.mpr H.B)
  (one_div_pos.mpr H.C)))
lemma W : 0<Y.W := one_div_pos.mpr (Real.sqrt_pos.mpr
  (add_pos one_pos (mul_pos H.k H.k)))
lemma r2 : 0<Y.r2 := one_div_pos.mpr (add_pos_of_pos_of_nonneg
  (one_div_pos.mpr H.B) (mul_self_nonneg _))
lemma R2 : 0<Y.R2 := add_pos H.r2 (mul_pos H.S (mul_pos (mul_pos H.pos H.pos) two_pos))
lemma l0 : 0<Y.l := H.beta.trans_le H.l
lemma L0 : 0<Y.L := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
  (mul_pos H.k H.k) (mul_self_nonneg _))
lemma gamma : 0<Y.γ := div_pos (mul_pos H.x0 H.o) H.t
end Alpha.Data.Good

end PL01.Family.TwoQuery.Slate

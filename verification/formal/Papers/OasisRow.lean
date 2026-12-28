import Papers.OasisBase
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {x : ℝ} {v : ℝ → Point Upper.cfg} {Y : Upper.Data}
namespace Upper.Data
variable (Y : Data)

def row : Chart where
  a := Y.p/Y.e
  x := Y.x
  B := (Y.e*Y.B)^2
  C := (Y.e^2*Y.Z)^2
  b := Y.e*Y.B
  z := Y.e^2*Y.Z
  y := Y.e*Y.y
  k := Y.k/Y.e
  o := Y.o
  τ := Y.tau
  W := Y.e*Y.W0
  w := Y.e^2*Y.W1
  α := Y.e*Y.U
  β := Y.K
  t := Y.e*Y.T
  s := Y.e^2*Y.V
  L := Y.L0/Y.e
  l := Y.L1/Y.e^2
  r2 := Y.e^2*Y.r2
  R2 := Y.R2
  S := Y.e*(Y.R2-Y.e^2*Y.r2)/(2*Y.p)
  γ := Y.e^2*Y.gam
  g := Y.e^2*Y.g
  j := 0
  d := Y.e*Y.d/Y.p
  q := Y.e^3*(Y.e*Y.v2/2+Y.Z*Y.P12)
  inv := Y.iv/Y.e^2
  qU := Y.e^2*Y.qU
end Upper.Data
namespace Upper.Data.Good
variable (H : Y.Good)
include H

omit H in
lemma x_eq : Y.x=Y.e^3*Y.X := by rw [Data.x];ring
lemma x0 : 0<Y.x := by rw [x_eq];exact mul_pos (pow_pos H.pos 3) H.X
lemma tap : 0<Y.e*Y.T := mul_pos H.pos H.T
lemma beforeT : Y.e*Y.T<Y.tau := sub_pos.mp H.before
lemma tau : 0<Y.tau := H.tap.trans H.beforeT
lemma o : 0<Y.o := by
  have ht := H.tau
  rw [Data.tau] at ht
  exact ((div_pos_iff.mp ht).resolve_right (fun h => (Real.sqrt_nonneg _).not_gt h.2)).2
lemma y : 0<Y.y := mul_pos H.B H.o
lemma small : Y.e*Y.B<1 := sub_pos.mp H.side
lemma ratio : Y.e*Y.X<Y.B^2 := by
  have ht := H.tau
  rw [Data.tau] at ht
  have hi := (div_pos_iff.mp ht).resolve_right (fun h => H.o.not_ge h.2.le)
  rw [sq]
  exact (div_lt_one (mul_pos H.B H.B)).mp (sub_pos.mp hi.1)
lemma xB : Y.x<(Y.e*Y.B)^2 := by
  rw [Data.x,mul_pow,← sq]
  exact mul_lt_mul_of_pos_left H.ratio (sq_pos_of_pos H.pos)
lemma unit : (Y.e*Y.B)^2<1 := pow_lt_one₀ (mul_pos H.pos H.B).le H.small (by decide)
lemma k : 0<Y.k := div_pos (sub_pos.mpr (H.xB.trans H.unit)) H.y
lemma o_sq : Y.o^2=1-(Y.e^2*Y.X/Y.B)^2 := by
  have h := H.o
  rw [Data.o] at h
  rw [Data.o,Real.sq_sqrt (Real.sqrt_pos.mp h).le]
  ring
lemma ellipse : (Y.e*Y.B)^2=Y.x^2+(Y.e*Y.y)^2 := by
  have hb := H.B
  rw [x_eq,Data.y,mul_pow Y.e (Y.B*Y.o),mul_pow Y.B,H.o_sq]
  field_simp
  ring
end Upper.Data.Good

end PL01.Family.TwoQuery.Slate

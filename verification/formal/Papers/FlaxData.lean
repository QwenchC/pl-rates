import Papers.FlaxArc
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {s : ℝ} {V : ℝ → Point Delta.cfg} {Y : Delta.Data}
namespace Delta.Data
variable (Y : Data)

def k := (1-Y.x)/Y.y
def w2 := 1/(1/Y.B+1/Y.C)
def W := √(1/(1+Y.k*Y.k))
def α := √(1/Y.R2-1)
def β := √(1/Y.C+Y.t*Y.t)
def γ := Y.x*Y.o/Y.t
def inv := 1-Y.x+Y.D*(Y.e*(Y.x*Y.o))
def gapK := (Y.D*(Y.tau+Y.t)+Y.S*(Y.e*2)/(Y.r2*Y.R2))/(1/Y.z+Y.Kr)
def zK := Y.W*Y.gapK/(1+Y.W^2*Y.Kr/Y.z)
def gapU := (Y.D*(Y.tau+Y.t)+Y.X*(Y.mon+Y.x*Y.less)/(Y.y*(Y.y*Y.S))+
  Y.S*(Y.e*2)/(Y.r2*Y.R2))/(Y.K+1/Y.z)
def zU := (√Y.W2)*Y.gapU/(1+Y.W2*Y.K/Y.z)

structure Base : Prop where
  X : 0<Y.X
  B : 0<Y.B
  C : 0<Y.C
  d : 0<Y.d
  D : 0<Y.D
  t : 0<Y.t
  S : 0<Y.S
  less : 0<Y.less
  notX : 0<Y.notX
  unit : 0<Y.oneB
  across : 0<Y.across
  low : 0<Y.low
  wr : 0<Y.wr
  reach : 0<Y.reach
  disc : 0<Y.disc
  cap : 0<Y.cap
  dec : 0<Y.dec
  eq0 : Y.res0=0
  eq1 : Y.res1=0
  eq2 : Y.res2=0
  eq3 : Y.res3=0
  eq4 : Y.res4=0

structure Good : Prop extends Y.Base where
  pos : 0<Y.e
  atom : 0≤Y.j
  room : 0≤Y.free
  mon : 0≤Y.mon

end Delta.Data

lemma Delta.Runs.base (H : Delta.Runs V s) : (Delta.atE V s).Base :=
  ⟨H.X_pos,H.B_pos,H.C_pos,H.d_pos,H.D_pos,H.t_pos,H.S_pos,H.less_pos,H.notX_pos,
   H.oneB_pos,H.across_pos,H.low_pos,H.wr_pos,H.reach_pos,H.disc_pos,H.cap_pos,
   H.dec_pos,H.eq0,H.eq1,H.eq2,H.eq3,H.eq4⟩

namespace Delta.Data.Base
variable (H : Y.Base)
include H

lemma xB : Y.x<Y.B := sub_pos.mp H.notX
lemma B1 : Y.B<1 := sub_pos.mp H.unit
lemma b : 0<Y.b := Real.sqrt_pos.mpr H.B
lemma z : 0<Y.z := Real.sqrt_pos.mpr H.C
lemma b2 : Y.b^2=Y.B := sq_sqrt H.B.le
lemma z2 : Y.z^2=Y.C := sq_sqrt H.C.le
lemma w2pos : 0<Y.w2 := one_div_pos.mpr (add_pos (one_div_pos.mpr H.B) (one_div_pos.mpr H.C))
lemma w : 0<Y.w := Real.sqrt_pos.mpr H.w2pos
lemma w2 : Y.w^2=Y.w2 := sq_sqrt H.w2pos.le
lemma winv : 1/Y.w^2=1/Y.B+1/Y.C := by rw [H.w2,Data.w2,one_div_one_div]
lemma r_pos : 0<Y.r2 := one_div_pos.mpr
  (add_pos_of_pos_of_nonneg (one_div_pos.mpr H.w2pos) (mul_self_nonneg _))
lemma R_pos : 0<Y.R2 := add_pos_of_pos_of_nonneg H.r_pos
  (mul_nonneg H.S.le (mul_nonneg (mul_self_nonneg _) two_pos.le))
lemma V_pos : 0<Y.V2 := one_div_pos.mpr
  (add_pos_of_pos_of_nonneg (one_div_pos.mpr H.w2pos) (mul_self_nonneg _))
end Delta.Data.Base
namespace Delta.Data
variable (Y : Data)
lemma r_eq : Y.r2=1/(1/Y.B+1/Y.C+Y.t^2) := by
  change 1/(1/Y.w2+Y.t*Y.t)=_
  rw [Data.w2,one_div_one_div,sq]
lemma R_eq : Y.R2=Y.r2+2*Y.e^2*Y.S := by rw [Data.R2];ring
end Delta.Data

end PL01.Family.TwoQuery.Slate

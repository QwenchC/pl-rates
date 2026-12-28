import Papers.MapleFlow
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

variable {F : ℝ → Node} {z u : ℝ}
namespace Flow
variable (L : Flow F u) (G : (F u).Good z)
include L G

lemma o : ContinuousAt (fun s => (F s).o) u := L.y.div L.b G.b.ne'
lemma τ : ContinuousAt (fun s => (F s).τ) u :=
  ((L.x.div L.B G.pos.ne').const_sub 1).div (L.o G) G.o.ne'
lemma w : ContinuousAt (fun s => (F s).w z) u := by
  have hp := Real.sqrt_pos.mp (one_div_pos.mp G.w)
  exact (continuousAt_const (y:=(1:ℝ))).div
    (((continuousAt_const.div L.B G.pos.ne').add_const (1/z^2)).sqrt)
    (Real.sqrt_pos.mpr hp).ne'
omit G in
lemma l : ContinuousAt (fun s => (F s).l z) u := by
  exact ((L.t.pow 2).add_const (1/z^2)).sqrt
lemma J : ContinuousAt (fun s => (F s).J₀ z) u :=
  price_ct (L.o G) (L.w G) (L.τ G) L.t L.b L.l L.β G.l
lemma clipped : ContinuousAt (fun s => (F s).trimmed z) u := by
  have ht : ContinuousAt (fun s => min (F s).t (F s).τ) u := L.t.min (L.τ G)
  have hl : ContinuousAt (fun s => lengthT z (min (F s).t (F s).τ)) u :=
    ((ht.pow 2).add_const (1/z^2)).sqrt
  exact price_ct (L.o G) (L.w G) (L.τ G) ht L.b hl (L.β.min hl) (lengthT_pos G.zpos _)
lemma r2 : ContinuousAt (fun s => (F s).r2) u :=
  continuousAt_const.div ((continuousAt_const.div L.B G.pos.ne').add (L.β.pow 2))
    (add_pos (one_div_pos.mpr G.pos) (sq_pos_of_pos G.tail)).ne'
omit G in
lemma d (h : (F u).Good X.z) : ContinuousAt (fun s => (F s).d X) u :=
  ((((L.r2 h).const_sub X.R2).div_const (2*X.a)).sub L.x).add ((L.J h).div_const X.a)
omit G in
lemma paid (h : (F u).Good X.z) : ContinuousAt (fun s => (F s).paid X) u :=
  ((((L.r2 h).const_sub X.R2).div_const (2*X.a)).sub L.x).add ((L.clipped h).div_const X.a)
end Flow

end PL01.Family.TwoQuery.Slate.Motion

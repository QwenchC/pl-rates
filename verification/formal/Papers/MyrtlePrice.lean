import Papers.MyrtleStart
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {P : Sample Y} {s t u v : ℝ}
namespace Sample.Proper
variable (H : Y.Good) (M : P.Proper)
include M

omit M in
lemma y (P : Sample Y) : P.y=P.node.y := by rw [Sample.y,Node.y,sq];rfl
omit M in
lemma k (P : Sample Y) : P.k=P.node.k := by rw [Sample.k,y];rfl
omit M in
lemma o (P : Sample Y) : P.o=P.node.o := by rw [Sample.o,y];rfl
omit M in
lemma τ (P : Sample Y) : P.τ=P.node.τ := by rw [Sample.τ,o];rfl
omit M in
lemma W (P : Sample Y) : P.W=Pattern.width P.node.k := by
  rw [Sample.W,k,Pattern.width,Pattern.reach,one_mul,sq]
omit M in
lemma L (P : Sample Y) (s : ℝ) : P.L s=cornerLength P.node.k s := by
  rw [Sample.L,k,cornerLength,sq,sq]
omit M in
lemma cap (P : Sample Y) (s : ℝ) : P.cap s=cornerLength P.node.k s-Y.alpha := by
  rw [Sample.cap,L,Raw.alpha_eq]
lemma angle : 0≤P.τ := by rw [τ];exact (M.good.side_of M.bound).head
lemma kt : 0<P.k := by rw [k];exact M.good.k
omit M in
lemma wt (P : Sample Y) : 0<P.W := by rw [W];exact width_pos _
lemma length_pos (s : ℝ) : 0<P.L s := by rw [L];exact cornerLength_pos M.good.k _
lemma l_pos : 0<P.l := by rw [M.length];exact M.good.l
lemma tt : 0<P.β := M.good.tail
lemma b_pos : 0<P.b := M.good.b

include H
omit M in
lemma w (P : Sample Y) : P.w=P.node.w Y.z := by rw [Node.w,H.z2];rfl
lemma w_pos : 0<P.w := by rw [w H];exact M.good.w
lemma g₀ : P.g₀=P.node.J₀ Y.z := by
  have h := M.w_pos H
  have ht := M.top
  have ht' := M.angle
  rw [Sample.g₀,compressed_sag h (by positivity),Raw.pair_eq M.b_pos,M.price,
    Sample.near,M.length,τ,o,w H]
  rfl
lemma d (off : Bool) : P.d=P.node.d (Y.row off) := by
  rw [Sample.d,M.g₀ H,M.scale,Raw.a_eq];rfl
lemma free (off : Bool) : P.free=P.node.free (Y.row off) := by
  rw [Sample.free,M.d H off,M.scale];rfl
end Sample.Proper

end PL01.Family.TwoQuery.Slate.Motion

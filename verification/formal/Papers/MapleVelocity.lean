import Papers.MapleOrigin
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

def rate (F : ℝ → Node) (g : Node → ℝ) := deriv (fun t => g (F t)) 0
def swing (F : ℝ → Node) := rate F (fun P => 1/P.B)
def endRate (F : ℝ → Node) := rate F Node.r2/2
def innerRate (F : ℝ → Node) (z : ℝ) :=
  rate F (fun P => Pattern.reach P.b (P.l z)^2)/2
variable {P : Node} {F : ℝ → Node}
namespace Along
variable (H : X.Root) (N : Along X F)
include H N

lemma good : (F 0).Good X.z := N.root.symm ▸ Seed.good H

lemma near : ∀ᶠ t in 𝓝 (0:ℝ),(F t).Good X.z := by
  have G := N.good H
  have hx := N.x.continuousAt
  have hb := N.B.continuousAt
  have hh : ContinuousAt (fun t => (F t).x^2) 0 := hx.pow _
  filter_upwards [continuousAt_const.eventually_lt hb G.pos,hh.eventually_lt hb G.side,
    hx.eventually_lt continuousAt_const G.front,
    continuousAt_const.eventually_lt N.β.continuousAt G.tail] with t h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,G.zpos,h₄⟩

omit H in
lemma dx : HasDerivAt (fun t => (F t).x) (rate F Node.x) 0 := N.x.hasDerivAt
omit H in
lemma dB : HasDerivAt (fun t => (F t).B) (rate F Node.B) 0 := N.B.hasDerivAt
omit H in
lemma dt : HasDerivAt (fun t => (F t).t) (rate F Node.t) 0 := N.t.hasDerivAt
omit H in
lemma dβ : HasDerivAt (fun t => (F t).β) (rate F Node.β) 0 := N.β.hasDerivAt
lemma dy : HasDerivAt (fun t => (F t).y) (rate F Node.y) 0 :=
  ((N.B.sub (N.x.pow 2)).sqrt (sub_pos.mpr (N.good H).side).ne').hasDerivAt
lemma db : HasDerivAt (fun t => (F t).b) (rate F Node.b) 0 :=
  (N.B.sqrt (N.good H).pos.ne').hasDerivAt
lemma dk : HasDerivAt (fun t => (F t).k) (rate F Node.k) 0 :=
  ((N.x.const_sub 1).div (N.dy H).differentiableAt (N.good H).y.ne').hasDerivAt
lemma do' : HasDerivAt (fun t => (F t).o) (rate F Node.o) 0 :=
  ((N.dy H).differentiableAt.div (N.db H).differentiableAt (N.good H).b.ne').hasDerivAt
lemma dτ : HasDerivAt (fun t => (F t).τ) (rate F Node.τ) 0 := by
  have h := N.good H
  exact (((N.x.div N.B h.pos.ne').const_sub 1).div (N.do' H).differentiableAt h.o.ne').hasDerivAt
lemma dInv : HasDerivAt (fun t => 1/(F t).B) (swing F) 0 :=
  ((differentiableAt_const (1:ℝ)).div N.B (N.good H).pos.ne').hasDerivAt
lemma dw : HasDerivAt (fun t => (F t).w X.z) (rate F (fun P => P.w X.z)) 0 := by
  have hh := add_pos (one_div_pos.mpr (N.good H).pos) (one_div_pos.mpr (sq_pos_of_pos H.height))
  exact ((differentiableAt_const (1:ℝ)).div
    (((N.dInv H).differentiableAt.add_const (1/X.z^2)).sqrt hh.ne') (Real.sqrt_pos.mpr hh).ne').hasDerivAt
lemma dl : HasDerivAt (fun t => (F t).l X.z) (rate F (fun P => P.l X.z)) 0 :=
  (((N.t.pow 2).add_const (1/X.z^2)).sqrt (Real.sqrt_pos.mp (N.good H).l).ne').hasDerivAt
lemma dr : HasDerivAt (fun t => (F t).r2) (2*endRate F) 0 := by
  rw [endRate,mul_div_cancel₀ _ two_ne_zero]
  have h := N.good H
  exact ((differentiableAt_const (1:ℝ)).div ((N.dInv H).differentiableAt.add (N.β.pow 2))
    (add_pos (one_div_pos.mpr h.pos) (sq_pos_of_pos h.tail)).ne').hasDerivAt
end Along

end PL01.Family.TwoQuery.Slate.Motion

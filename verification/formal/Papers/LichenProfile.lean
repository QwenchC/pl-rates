import Papers.LichenPair
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ h x y u s t c K J : ℝ}
structure Profile (N : ℕ) where
  p : Ix N
  q : Ix N
  δ : ℝ
  price : ℝ
  M : Mat N
  I : Finset (Ix N)
  B : Jet (Ix N)
  h : ℝ

namespace Profile
variable (r : Profile N)
def axis := freq r.M r.I r.B.t
def dir := aimed r.M r.I r.B
def spin := bend r.M r.I r.B.t
def step (u : ℝ) := fly r.M r.δ r.I r.B u
def last := r.step r.h
def dial (u : ℝ) := dilation r.M r.δ r.I r.B.t u
def tangent := Saddle.coef r.M r.I
def a := r.tangent r.p
def b := r.tangent r.q
def ω := 1/Saddle.speed r.M
def rate := chargeRate r.price r.last
def leg (x : ℝ) := r.last.path-(r.step x).path
def Z (x : ℝ) := moment r.δ r.axis 1 (r.δ*r.spin) 1 r.spin x
def W (x : ℝ) := moment r.δ r.axis r.B.t (r.δ*1) 1 r.spin x

structure Good : Prop where
  dual : Dual r.p r.δ r.price r.last
  start : ∃ I, Route r.M r.δ I r.B ∧ r.I ⊆ I
  prior : ∀ i, 0 < Saddle.coef r.M Finset.univ i
  pos : 0 < r.h
  segment : Leg r.M r.δ r.I r.B r.h
  endRate : 0.95 ≤ r.dial r.h
  p_pos : 0 < r.p.val
  next : r.q.val=r.p.val+1
  tail : r.I={r.p,r.q}
  pay : ∀ i, 1/10 ≤ (prices r.p r.δ r.price r.last).ζ i

namespace Good
variable {r : Profile N} (v : r.Good)
include v
lemma dp : 0 < r.δ := v.dual.scale
lemma fp : 0 < r.axis := v.segment.axis.fp
lemma kp : r.p < r.q := by rw [Fin.lt_def,v.next];omega
lemma hm : r.p ∈ r.I := by rw [v.tail];simp
lemma hn : r.q ∈ r.I := by rw [v.tail];simp
lemma ap : 0 < r.a := v.segment.dir _ v.hm
lemma bp : 0 < r.b := v.segment.dir _ v.hn
lemma rp : 0 < r.rate := v.dual.rate
lemma arc : Segment r.M r.δ r.I r.B r.h r.last.t :=
  ⟨v.start,v.segment,v.pos.le,le_rfl⟩
lemma path (hx : x ∈ Icc (0:ℝ) r.h) : Route r.M r.δ r.I (r.step x) := v.arc.part hx
lemma complete : Route r.M r.δ r.I r.last := v.path (right_mem_Icc.mpr v.pos.le)
lemma speed : 0 < r.ω :=
  one_div_pos.mpr (one_div_pos.mpr (sqrt_pos.mpr v.complete.mass_pos))
lemma step_time (hx : x ∈ Icc (0:ℝ) r.h) : 0 < (r.step x).t := (v.path hx).tp v.dp
end Good
end Profile

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin

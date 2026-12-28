import Papers.MyrtleFlow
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
variable {F : ℝ → Sample Y} {q : ℝ → ℝ}

def trace (F : ℝ → Sample Y) (t : ℝ) := (F t).node
structure Linked (off : Bool) (F : ℝ → Sample Y) : Prop where
  along : Along (Y.row off) (trace F)
  check : ∀ᶠ t in 𝓝 (0:ℝ),(F t).Proper

theorem LocalParam.link (H : Y.Good) {D : ℝ → LocalParam} (h : D 0=LocalParam.start Y)
    (B : LocalParam.Regular D 0) (off : Bool) :
    Linked off (fun t => (D t).sample Y) := by
  have h₀ : (D 0).Legal Y := h.symm ▸ startLegal H
  have ht := (B.near h₀).mono (fun t he => he.proper H)
  refine ⟨⟨?_,B.x,B.B h₀,B.β h₀,B.t h₀,ht.mono (fun _ h' => h'.fixed)⟩,ht⟩
  change (D 0).point Y=_
  rw [h,to_origin H]

namespace Linked
variable (H : Y.Good) (T : (Y.row off).Root) (M : Linked off F)
include H T M

omit T in
lemma free_near : (fun t => (F t).free) =ᶠ[𝓝 0]
    (fun t => (trace F t).free (Y.row off)) :=
  M.check.mono (fun _ ht => ht.free H off)
omit T in
lemma margin_near : (fun t => (F t).merit (q t)) =ᶠ[𝓝 0]
    (fun t => (trace F t).margin (Y.row off) (q t)) :=
  M.check.mono (fun _ ht => ht.merit H off _)
omit H in
lemma k_cont : ContinuousAt (fun t => (F t).k) 0 := by
  simp only [Sample.Proper.k]
  exact (M.along.dk T).continuousAt
omit H in
lemma start : (F 0).k=Y.k := by
  rw [Sample.Proper.k]
  change (trace F 0).k=(Y.row off).k
  rw [M.along.root,Seed.k T]
lemma balance_near (h₀ : 0≤q 0) (hq : ContinuousAt q 0) : (fun t => (F t).balance (q t))
    =ᶠ[𝓝 0] (fun t => (trace F t).balance (Y.row off) (q t)) := by
  have hw : ContinuousAt (fun t => (F t).W) 0 := by
    simp only [Sample.Proper.W]
    exact (width_diff (M.along.dk T).differentiableAt).continuousAt
  have ht : ContinuousAt (fun t => (F t).turn (q t)) 0 := by
    unfold Sample.turn;fun_prop
  have hs : 0<(F 0).turn (q 0) := by
    have hz := H.z
    have hu := Sample.Proper.wt (F 0)
    unfold Sample.turn
    positivity
  filter_upwards [M.check,continuousAt_const.eventually_lt ht hs] with t hu he
  exact hu.balance H off he
end Linked

end PL01.Family.TwoQuery.Slate.Motion

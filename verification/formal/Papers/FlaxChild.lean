import Papers.FlaxSigns
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {s : ℝ} {V : ℝ → Point Delta.cfg} {Y : Delta.Data}

namespace Expr
def child (b : Bool) : Expr → Expr
  | .add x y | .sub x y | .mul x y | .quot _ x y => if b then y else x
  | .root _ x | .arc _ x | .phi _ x => x
  | x => x

def down (e : Expr) : List Bool → Expr
  | [] => e
  | b::l => (e.child b).down l
variable {A : Grid} {e : Expr} {D : Supply} {x : ℕ → Jet}

lemma arc_ok {X : Jet} {d : Advice} (h : (d.jetAngle A X).ok=true) : X.ok=true := by
  unfold Advice.jetAngle at h
  split at h
  · simp only [Grid.localAngle,Grid.mul,Bool.and_eq_true] at h
    exact h.1.1.1
  simp only [Grid.rotate,Grid.add,Grid.mul,Bool.and_eq_true] at h
  exact h.2.1.1.1.1.2.1.1.2
lemma quo_ok {X Y Z : Jet} (h : (A.quot X Y Z).ok=true) : X.ok=true ∧ Y.ok=true := by
  simp only [Grid.quot,Grid.inflate,Grid.sub,Grid.mul,Bool.and_eq_true] at h
  exact ⟨h.1.2.1.1.1,h.1.2.1.1.2.1.1.1⟩
lemma root_ok {X Y : Jet} (h : (A.root X Y).ok=true) : X.ok=true := by
  simp only [Grid.root,Grid.inflate,Grid.sub,Bool.and_eq_true] at h
  exact h.1.1.1.2.1.1.1
lemma arg_ok (h : (e.check A D x).ok=true) (b : Bool) : ((e.child b).check A D x).ok=true := by
  cases e with
  | arg | con | qtr => exact h
  | arc i e => exact arc_ok (d:=D i) (X:=e.check A D x) h
  | root i e => exact root_ok (X:=e.check A D x) (Y:=(D i).guess.jet A) h
  | quot i f g =>
    have hk := quo_ok (X:=f.check A D x) (Y:=g.check A D x) (Z:=(D i).guess.jet A) h
    cases b
    · exact hk.1
    · exact hk.2
  | phi i e =>
    change (A.phi (e.check A D x) 1 (D i).len).ok=true at h
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
  | add f g | sub f g | mul f g =>
    have hh : (f.check A D x).ok=true ∧ (g.check A D x).ok=true := by
      exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    cases b
    · exact hh.1
    · exact hh.2

lemma down_ok (h : (e.check A D x).ok=true) (p : List Bool) :
    ((e.down p).check A D x).ok=true := by
  induction p generalizing e with
  | nil => exact h
  | cons b p ih => exact ih (arg_ok h b)
end Expr

end PL01.Family.TwoQuery.Slate

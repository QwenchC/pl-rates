import Papers.CedarTrend
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}

inductive Test
  | check | pos | neg | up | down | posOrUp | negOrDown | crosses | falls
def Test.run (A : Grid) (e : Jet) : Test → Bool
  | check => e.ok
  | pos => A.provePos e
  | neg => A.proveNeg e
  | up => A.upward e
  | down => A.downward e
  | posOrUp => A.provePos e || A.upward e
  | negOrDown => A.proveNeg e || A.downward e
  | crosses => A.provePos e || A.proveNeg e || A.upward e
  | falls => A.provePos e || A.proveNeg e || A.downward e
def Test.fact (f : ℝ → ℝ) (t : ℝ) : Test → Prop
  | check => True
  | pos => 0<f t
  | neg => f t<0
  | up => 0<deriv f t
  | down => deriv f t<0
  | posOrUp => 0<f t ∨ 0<deriv f t
  | negOrDown => f t<0 ∨ deriv f t<0
  | crosses => 0<f t ∨ f t<0 ∨ 0<deriv f t
  | falls => 0<f t ∨ f t<0 ∨ deriv f t<0

lemma Test.valid {X : Jet} {k : Test} (h : k.run A X=true) : X.ok=true := by
  cases k <;> simp only [Test.run,Grid.provePos,Grid.proveNeg,Grid.upward,Grid.downward,
    Bool.and_eq_true,Bool.or_eq_true] at h <;> tauto

lemma Test.sound {D : Patch A} {F : System} (H : D.Tested F) {k : Test} {e : Expr}
    (h : k.run A (D.obs e)=true) (hs : |s|≤1/2) : k.fact (D.val F e) s := by
  have hs' : |s|≤1 := by linarith
  have p := fun h => H.positive_value e h hs'
  have q := fun h => H.negative_value e h hs'
  have u := fun h => H.up (e:=e) h hs
  have d := fun h => H.down (e:=e) h hs
  cases k <;> simp only [Test.run,Test.fact,Bool.or_eq_true,or_assoc] at h ⊢
  · exact p h
  · exact q h
  · exact u h
  · exact d h
  · exact h.imp p u
  · exact h.imp q d
  · exact h.imp p (Or.imp q u)
  · exact h.imp p (Or.imp q d)

structure Rule where
  expr : Expr
  test : Test
def requirements (D : Patch A) (P : List Rule) : Bool :=
  P.all (fun r => r.test.run A (D.obs r.expr))
def verify (D : Patch A) (F : System) (P : List Rule) : Bool :=
  D.test F && requirements D P
structure Verified (D : Patch A) (F : System) (P : List Rule) : Prop extends D.Tested F where
  more : requirements D P=true
lemma Verified.of_eq {D : Patch A} {F : System} {P : List Rule} (S : A.Small)
    (h : verify D F P=true) : Verified D F P :=
  ⟨⟨S,(Bool.and_eq_true_iff.mp h).1⟩,(Bool.and_eq_true_iff.mp h).2⟩
lemma Verified.rule {D : Patch A} {F : System} {P : List Rule} (H : Verified D F P)
    (r : Rule) (hr : r∈P) : r.test.run A (D.obs r.expr)=true :=
  List.all_eq_true.mp H.more r hr

end PL01.Family.TwoQuery.Slate

import Papers.ZephyrSlope
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}
variable {E : Patch (solo A)}
namespace Partner
variable (H : Partner D E) (G : D.Tested F)
include H G

lemma increasing (h : A.upward (observe D E e)=true) (hs : |s|≤1/2) :
    0<deriv (normVal D F e) s := by
  simp only [Grid.upward,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh : 3*(A.rest (observe D E e):ℝ)<A.atInt (observe D E e) 1 := by exact_mod_cast h.2
  have hl := abs_le.mp (H.slope G h.1 hs)
  exact pos_of_mul_pos_right (by linarith : 0<(A.unit:ℝ)*deriv (normVal D F e) s) A.up_real.le
lemma decreasing (h : A.downward (observe D E e)=true) (hs : |s|≤1/2) :
    deriv (normVal D F e) s<0 := by
  simp only [Grid.downward,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh : (A.atInt (observe D E e) 1:ℝ)< -3*A.rest (observe D E e) := by exact_mod_cast h.2
  have hl := abs_le.mp (H.slope G h.1 hs)
  exact neg_of_mul_neg_right (by linarith : (A.unit:ℝ)*deriv (normVal D F e) s<0) A.up_real.le

lemma check {k : Test} (h : k.run A (observe D E e)=true) (hs : |s|≤1/2) :
    k.fact (normVal D F e) s := by
  have hs' : |s|<1 := by linarith
  have p := fun h => H.pos G (e:=e) h hs'
  have q := fun h => H.neg G (e:=e) h hs'
  have u := fun h => H.increasing G (e:=e) h hs
  have d := fun h => H.decreasing G (e:=e) h hs
  cases k <;> simp only [Test.run,Test.fact,Bool.or_eq_true,or_assoc] at h ⊢
  · exact p h
  · exact q h
  · exact u h
  · exact d h
  · exact h.imp p u
  · exact h.imp q d
  · exact h.imp p (Or.imp q u)
  · exact h.imp p (Or.imp q d)

end Partner

end PL01.Family.TwoQuery.Slate.Profit

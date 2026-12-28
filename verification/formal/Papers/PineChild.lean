import Papers.GroveGuide
import Papers.FlaxBound
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {A B : Grid} {e : Expr} {G : Supply} {V : ℕ → Box} {W : ℕ → ℝ}
  {z : ℂ} {t s : ℝ} {J : Guide}

lemma valid_angle {X : Box} {d : Advice} (h : (angleEval A d X).ok=true) : X.ok=true := by
  unfold angleEval at h
  split at h
  · simp only [localAngle,mul,Bool.and_eq_true] at h
    exact h.1.1
  simp only [rotate,add,mul,Bool.and_eq_true] at h
  exact h.2.1.1.1.2.1.2

lemma valid_quot {X Y Z : Box} (h : (quot A X Y Z).ok=true) : X.ok=true ∧ Y.ok=true := by
  simp only [quot,inflate,sub,mul,Bool.and_eq_true] at h
  exact ⟨h.1.2.1.1,h.1.2.1.2.1.1⟩

lemma valid_root {X Y : Box} (h : (root A X Y).ok=true) : X.ok=true := by
  simp only [root,inflate,sub,Bool.and_eq_true] at h
  exact h.1.1.1.2.1.1

lemma valid_child (h : (check A G V e).ok=true) (b : Bool) :
    (check A G V (e.child b)).ok=true := by
  cases e with
  | arg | con | qtr => exact h
  | arc i e => exact valid_angle (d:=G i) (X:=check A G V e) h
  | root i e => exact valid_root (X:=check A G V e) (Y:=candidate A (G i)) h
  | quot i f g =>
    have hk := valid_quot (X:=check A G V f) (Y:=check A G V g) (Z:=candidate A (G i)) h
    cases b
    · exact hk.1
    · exact hk.2
  | phi i e =>
    change (phi A (check A G V e) 1 (G i).len).ok=true at h
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
  | add f g | sub f g | mul f g =>
    have hh : (check A G V f).ok=true ∧ (check A G V g).ok=true :=
      Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    cases b
    · exact hh.1
    · exact hh.2

lemma valid_down (h : (check A G V e).ok=true) (p : List Bool) :
    (check A G V (e.down p)).ok=true := by
  induction p generalizing e with
  | nil => exact h
  | cons b p ih => exact ih (valid_child h b)

end PL01.Family.TwoQuery.Slate.Plane

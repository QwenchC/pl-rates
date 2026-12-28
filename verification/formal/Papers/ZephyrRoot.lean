import Papers.YarrowJunction
import Papers.ProfileEnd
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}

def solo (A : Grid) : Grid := ⟨A.d,1,A.bits⟩
def zero (A : Grid) : Fin (solo A).n := ⟨0,Nat.zero_lt_one⟩
def scalar : System :=
  let e0 := Expr.arg 0
  let e1 := Expr.arg 1
  let e2 := Expr.arc 0 e1
  let e3 := Expr.mul e0 e0
  let e4 := Expr.mul e1 e3
  let e5 := Expr.add e2 e4
  let e6 := Expr.qtr
  let e7 := Expr.sub e5 e6
  fun i => match i with
    | 0 => e7
    | _ => Expr.con 0 1


def baseline (x : ℝ) := Profile.root (ratio x)
lemma equation (x : ℝ) : arctan (baseline x)+x^2*baseline x=π/4 := by
  have hp : ratio x∈Ico (0:ℝ) 1 := ⟨by unfold ratio;positivity,ratio_lt _⟩
  simpa only [baseline,ratio_inv] using Profile.root_eq hp
lemma identify (h : arctan y+y*(x*x)-arctan 1=0) : y=baseline x := by
  rw [arctan_one] at h
  have he := equation x
  rcases lt_trichotomy y (baseline x) with h₁|h₁|h₁
  · linarith [arctan_strictMono h₁,mul_le_mul_of_nonneg_left h₁.le (sq_nonneg x)]
  · exact h₁
  linarith [arctan_strictMono h₁,mul_le_mul_of_nonneg_left h₁.le (sq_nonneg x)]

structure Partner (D : Patch A) (E : Patch (solo A)) : Prop where
  verified : E.Tested scalar
  center : D.mid=E.mid
  steps : D.width=E.width

variable {E : Patch (solo A)}
lemma Partner.time (H : Partner D E) (s : ℝ) : D.time s=E.time s := by
  unfold Patch.time Patch.center Patch.span
  rw [H.center,H.steps];rfl
lemma Partner.matching (H : Partner D E) (hs : |s|≤1) :
    E.root scalar s (zero A)=baseline (D.time s) := by
  have hh := congrFun (H.verified.system hs) (zero A)
  rw [H.time]
  apply identify
  change Expr.eval exactR (args (E.time s) (E.root scalar s)) (scalar 0)=0 at hh
  rw [← numeric_eq] at hh
  exact hh

end PL01.Family.TwoQuery.Slate.Profit

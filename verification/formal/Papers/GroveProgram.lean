import Papers.GroveRotate
import Papers.SlateExpr
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}
open Complex
variable {L₀ : Frame A} {M N : ℂ → ℂ} {f₀ g₀ : ℝ} {m : ℕ}

def candidate (A : Grid) (D : Advice) := seed A D.guess.p 0
def angleEval (A : Grid) (H : Advice) (u : Box) :=
  if H.m=0 then Plane.localAngle A u H.len else
    Plane.rotate A H.m H.n H.len u (candidate A H)
lemma Link.angle (H : Link L₀ X M f₀) (D : Advice) :
    Link L₀ (angleEval A D X) (fun t => D.complexAngle (M t)) (Real.arctan f₀) := by
  by_cases hm : D.m=0
  · simp only [angleEval,Advice.complexAngle,hm,ite_true]
    exact H.localAngle D.len
  simp only [angleEval,Advice.complexAngle,hm,ite_false]
  exact H.rotate (safe_seed L₀.dom.toRoom D.guess.p 0 L₀.z L₀.u) _ _ _

def run (A : Grid) (D : Supply) : Ops Box :=
  ⟨rat A,add A,sub A,mul A,fun i x y => quot A x y (candidate A (D i)),
    fun i x => root A x (candidate A (D i)),fun i => angleEval A (D i),
    fun i x => Plane.phi A x 1 (D i).len,quarter A⟩
def check (A : Grid) (D : Supply) (v : ℕ → Box) (e : Expr) :=
  e.eval (run A D) v

theorem check_link (e : Expr) (D : Supply) {V : ℕ → Box} {W : ℂ → ℕ → ℂ} {R : ℕ → ℝ}
    (h : ∀ i,Link L₀ (V i) (fun t => W t i) (R i)) :
    Link L₀ (check A D V e) (fun t => e.curve D (W t)) (e.real R) := by
  unfold check Expr.curve Expr.real
  induction e with
  | arg i => exact h i
  | con m n => exact L₀.rat m n
  | qtr => exact fun h => ⟨L₀.dom.quarter h,differentiableAt_const _,fun _ => rfl⟩
  | add x y hx hy => exact hx.add hy
  | sub x y hx hy => exact hx.sub hy
  | mul x y hx hy => exact hx.mul hy
  | quot j x y hx hy => exact hx.quot hy (safe_seed L₀.dom.toRoom (D j).guess.p 0 L₀.z L₀.u)
  | root j x hx => exact hx.root (safe_seed L₀.dom.toRoom (D j).guess.p 0 L₀.z L₀.u)
  | arc j x hx => exact hx.angle (D j)
  | phi j x hx => exact hx.phi 1 (D j).len

end PL01.Family.TwoQuery.Slate.Plane

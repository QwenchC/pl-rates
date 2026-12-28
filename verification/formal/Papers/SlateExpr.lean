import Papers.SlateOps
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}
variable {L₀ : Frame A} {M N : ℂ → ℂ} {f₀ g₀ : ℝ}

/-- Expressions shared by the analytic problem and the dyadic verifier.
Indices on elementary operations select guesses only on the verification side. -/
inductive Expr where
  | arg (i : ℕ)
  | con (m n : ℕ)
  | qtr
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | quot (j : ℕ) (x y : Expr)
  | root (j : ℕ) (x : Expr)
  | arc (j : ℕ) (x : Expr)
  | phi (j : ℕ) (x : Expr)

namespace Expr
def eval {T : Type} (O : Ops T) (V : ℕ → T) : Expr → T
  | .arg i => V i
  | .con m n => O.c m n
  | .qtr => O.qtr
  | .add x y => O.add (eval O V x) (eval O V y)
  | .sub x y => O.sub (eval O V x) (eval O V y)
  | .mul x y => O.mul (eval O V x) (eval O V y)
  | .quot j x y => O.div j (eval O V x) (eval O V y)
  | .root j x => O.root j (eval O V x)
  | .arc j x => O.arc j (eval O V x)
  | .phi j x => O.phi j (eval O V x)

def real (e : Expr) (v : ℕ → ℝ) := eval exactR v e
def curve (e : Expr) (D : Supply) (v : ℕ → ℂ) := eval (exactC D) v e
def check (e : Expr) (A : Grid) (D : Supply) (v : ℕ → Jet) := eval (run A D) v e

theorem link (e : Expr) (D : Supply) {V : ℕ → Jet} {W : ℂ → ℕ → ℂ} {R : ℕ → ℝ}
    (h : ∀ i,Link L₀ (V i) (fun t => W t i) (R i)) :
    Link L₀ (e.check A D V) (fun t => e.curve D (W t)) (e.real R) := by
  unfold check curve real
  induction e with
  | arg i => exact h i
  | con m n => exact L₀.rat m n
  | qtr => exact fun h => ⟨L₀.sm.quarter h,differentiableAt_const _,fun _ => rfl⟩
  | add x y hx hy => exact hx.add hy
  | sub x y hx hy => exact hx.sub hy
  | mul x y hx hy => exact hx.mul hy
  | quot j x y hx hy => exact hx.quot hy ((D j).guess.correct L₀.sm L₀.z L₀.u)
  | root j x hx => exact hx.root ((D j).guess.correct L₀.sm L₀.z L₀.u)
  | arc j x hx => exact hx.angle (D j)
  | phi j x hx => exact hx.phi 1 (D j).len
end Expr

end PL01.Family.TwoQuery.Slate

import Papers.SlateRotate
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}
variable {L₀ : Frame A} {M N : ℂ → ℂ} {f₀ g₀ : ℝ}

structure Guess where
  p : ℕ
  g : ℕ
def Guess.jet (H : Guess) (A : Grid) := A.seed H.p H.g 0
def Guess.value (H : Guess) (A : Grid) (z : ℂ) (U : ℕ → ℂ) :=
  model A (A.data 1 H.p) (A.data A.n H.g) z U/A.unit
lemma Guess.correct (H : Guess) (S : A.Small) (z : ℂ) (U : ℕ → ℂ) :
    Correct A z U (H.jet A) (H.value A z U) :=
  fun _ => (seed_ok S H.p H.g 0).ideal z U

structure Advice where
  guess : Guess
  m : ℕ
  n : ℕ
  len : ℕ
abbrev Supply := ℕ → Advice
def Advice.jetAngle (H : Advice) (A : Grid) (x : Jet) :=
  if H.m=0 then A.localAngle x H.len else A.rotate H.m H.n H.len x (H.guess.jet A)
def Advice.complexAngle (H : Advice) (z : ℂ) :=
  if H.m=0 then localAngle z else rotate ((H.m:ℝ)/H.n) z

lemma Link.angle (H : Link L₀ X M f₀) (D : Advice) :
    Link L₀ (D.jetAngle A X) (fun t => D.complexAngle (M t)) (Real.arctan f₀) := by
  by_cases hm : D.m=0
  · simp only [Advice.jetAngle,Advice.complexAngle,hm,ite_true]
    exact H.localAngle D.len
  simp only [Advice.jetAngle,Advice.complexAngle,hm,ite_false]
  exact H.rotate (D.guess.correct L₀.sm L₀.z L₀.u) D.m D.n D.len

structure Ops (T : Type) where
  c : ℕ → ℕ → T
  add : T → T → T
  sub : T → T → T
  mul : T → T → T
  div : ℕ → T → T → T
  root : ℕ → T → T
  arc : ℕ → T → T
  phi : ℕ → T → T
  qtr : T

def exactR : Ops ℝ :=
  ⟨fun m n => (m:ℝ)/n,(·+·),(·-·),(·*·),fun _ => (·/·),fun _ => Real.sqrt,
    fun _ => Real.arctan,fun _ => realPhi 1,Real.arctan 1⟩
def exactC (D : Supply) : Ops ℂ :=
  ⟨fun m n => (m:ℂ)/n,(·+·),(·-·),(·*·),fun _ => (·/·),fun _ => Complex.sqrt,
    fun i => (D i).complexAngle,fun _ => Slate.phi 1,(Real.arctan 1:ℂ)⟩
def run (A : Grid) (D : Supply) : Ops Jet :=
  ⟨A.rat,A.add,A.sub,A.mul,fun i x y => A.quot x y ((D i).guess.jet A),
    fun i x => A.root x ((D i).guess.jet A),fun i => (D i).jetAngle A,
    fun i x => A.phi x 1 (D i).len,A.quarter⟩

end PL01.Family.TwoQuery.Slate

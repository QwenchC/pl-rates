import Papers.SignsOver
/-! Polynomial coordinates on the product with one more copy of the real line. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}
open scoped Classical
universe u v
variable {α : Type u} {β : Type v} {R : Subring (α → ℝ)} {A B : Polynomial R} {s w : α}

def evalFiber (R : Subring (α → ℝ)) : R[X] →+* (α × ℝ → ℝ) where
  toFun P z := eval z.2 (atVar z.1 P)
  map_one' := by ext;simp
  map_mul' := by intros;ext;simp
  map_zero' := by ext;simp
  map_add' := by intros;ext;simp

def grow (R : Subring (α → ℝ)) := (evalFiber R).range

lemma grow_def {f : α × ℝ → ℝ} : f∈grow R ↔ ∃ P : R[X], (fun z : α × ℝ =>
    eval z.2 (atVar z.1 P))=f := Iff.rfl

lemma old {f : α → ℝ} (h : f∈R) : (fun z : α × ℝ => f z.1) ∈ grow R := by
  refine grow_def.mpr ⟨C ⟨f,h⟩,?_⟩
  ext z
  change eval z.2 (Polynomial.map (atPoint R z.1) _)=_
  rw [Polynomial.map_C,eval_C]
  rfl

lemma last (R : Subring (α → ℝ)) : (Prod.snd : α × ℝ → ℝ) ∈ grow R := by
  refine grow_def.mpr ⟨X,?_⟩
  ext z
  change eval z.2 (Polynomial.map (atPoint R z.1) _)=_
  rw [Polynomial.map_X,eval_X]

def Over (R : Subring (α → ℝ)) (D : Subring (β → ℝ)) (j : β → α) :=
  ∀ f∈R, (fun z => f (j z))∈D

variable {D : Subring (β → ℝ)} {j : β → α} {b₀ : β → ℝ}

lemma Over.adjoin (h : Over R D j) (ht : b₀∈D) : Over (grow R) D (fun z => (j z,b₀ z)) := by
  intro f hf
  obtain ⟨P,rfl⟩ := grow_def.mp hf
  clear hf
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add,Polynomial.eval_add]
    exact D.add_mem hP hQ
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,eval_mul,eval_pow]
    have e (z : β) : eval (b₀ z) (atVar (j z) (C a))=a.val (j z) := by
      change eval (b₀ z) (Polynomial.map (atPoint R (j z)) _)=_
      rw [Polynomial.map_C,eval_C];rfl
    have u (z : β) : eval (b₀ z) (atVar (j z) (X : R[X]))=b₀ z := by
      change eval (b₀ z) (Polynomial.map (atPoint R (j z)) _)=_
      rw [Polynomial.map_X,eval_X]
    simp only [e,u]
    exact D.mul_mem (h _ a.property) (D.pow_mem ht n)

end PL01.Family.RealSigns

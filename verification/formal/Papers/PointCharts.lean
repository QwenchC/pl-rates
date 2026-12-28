import Papers.ScalarRegion
/-! Finite-dimensional vector formulas via a real orthonormal basis. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q : α → Prop} {x y : ℝ}
open scoped RealInnerProductSpace
open Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {X Y W : α → E}

structure Vec (L : Logic) (R : Subring (α → ℝ)) (X : α → E) : Prop where
  test : ∀ a : E, Scalar L R (fun z => ⟪a,X z⟫)

lemma Scalar.sum {a : α → ι → ℝ} (h : ∀ i, Scalar L R (fun z => a z i)) (s : Finset ι) :
    Scalar L R (fun z => ∑ i∈s, a z i) := by
  induction s using Finset.induction_on with
  | empty => simp;exact Scalar.zero
  | insert i s e ih => simp only [Finset.sum_insert e];exact (h i).add ih

namespace Vec
lemma comp (h : Vec L R X) (e : Over R S j) : Vec L S (fun z => X (j z)) :=
  ⟨fun _ => (h.test _).comp e⟩
lemma fst (h : Vec L R X) : Vec L (grow R) (fun z => X z.1) := h.comp (Over.first R)
lemma cst [Full R] (a : E) : Vec L R (fun _ => a) := ⟨fun _ => .cst _⟩

lemma add (h : Vec L R X) (g : Vec L R Y) : Vec L R (fun z => X z+Y z) := by
  constructor;intro a;simp only [inner_add_right];exact (h.test a).add (g.test a)

lemma sub (h : Vec L R X) (g : Vec L R Y) : Vec L R (fun z => X z-Y z) := by
  constructor;intro a;simp only [inner_sub_right];exact (h.test a).sub (g.test a)

lemma smul (h : Vec L R X) (g : Scalar L R f) : Vec L R (fun z => f z • X z) := by
  constructor;intro a;simp only [real_inner_smul_right];exact g.mul (h.test a)

lemma branch (p : Good L R P) (h : Vec L R X) (g : Vec L R Y) :
    Vec L R (fun z => if P z then X z else Y z) := by
  constructor;intro a
  exact (Scalar.branch p (h.test a) (g.test a)).congr fun z => by split <;> rfl

variable [FiniteDimensional ℝ E]

lemma dot (h : Vec L R X) (g : Vec L R Y) : Scalar L R (fun z => ⟪X z,Y z⟫) := by
  let b := stdOrthonormalBasis ℝ E
  have e (i) := (h.test (b i)).mul (g.test (b i))
  refine (Scalar.sum (a:=fun z i => ⟪b i,X z⟫*⟪b i,Y z⟫) e Finset.univ).congr fun z => ?_
  simpa only [real_inner_comm (X z)] using b.sum_inner_mul_inner (X z) (Y z)

lemma norm (h : Vec L R X) : Scalar L R (fun z => ‖X z‖) :=
  (h.dot h).sqrt.congr fun _ => by rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

lemma eq (h : Vec L R X) (g : Vec L R Y) : Good L R (fun z => X z=Y z) :=
  ((h.sub g).norm.eq .zero).iff fun _ => by simp [sub_eq_zero]

end Vec

end PL01.Family.RealSigns

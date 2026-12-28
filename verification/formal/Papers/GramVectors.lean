import Papers.GramRows
/-! Inner-product equations for each finite rule. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.FiniteGram
open Submodule Module Matrix
open scoped MatrixOrder
variable {ι J : Type*}

open Req
variable {n : ℕ} {a m : ℝ} {d : ι → Site E}
variable {x : Key ι n → E} {z : Req ι → E × ℝ} {b : Nodes ι n → ℝ}

lemma average {x : J → E} {i k l : J} :
    (∀ j, gram ℝ x j l=(1/2:ℝ)*gram ℝ x j i+(1/2:ℝ)*gram ℝ x j k) ↔
      x l=(1/2:ℝ) • x i+(1/2:ℝ) • x k := by
  constructor
  · intro h
    let r := x l-((1/2:ℝ) • x i+(1/2:ℝ) • x k)
    have hr (j) : ⟪x j,r⟫=0 := by
      unfold r
      rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
      exact sub_eq_zero.mpr (h j)
    apply sub_eq_zero.mp
    change r=0
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    change ⟪x l-((1/2:ℝ) • x i+(1/2:ℝ) • x k),r⟫=0
    rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,hr,hr,hr]
    ring
  intro h j
  rw [gram_apply,gram_apply,gram_apply,h,inner_add_right,real_inner_smul_right,real_inner_smul_right]

structure Rep (d : ι → Site E) (x : Key ι n → E) (z : Req ι → E × ℝ)
    (b : Nodes ι n → ℝ) : Prop where
  orig : ∀ i, x (key n i)=old d i
  vec : ∀ u : Nodes ι n, x (V u)=(z u.val).1
  ht : ∀ u : Nodes ι n, b u=(z u.val).2

namespace Rep
variable (H : Rep d x z b)
include H

omit [InnerProductSpace ℝ E] in
lemma y (i : ι) : x (V (rt n i))=(d i).y := H.orig (.inr i)
omit [InnerProductSpace ℝ E] in
lemma g (i : ι) : x (G i)=(d i).g := H.orig (.inl i)

lemma charge (m : ℝ) (u : Nodes ι n) :
    val m (gram ℝ x) b u=energy m (z u.val) := by
  rw [val,H.ht,gram_apply,H.vec,real_inner_self_eq_norm_sq]
  rfl

lemma spread (u v : Nodes ι n) :
    gap (gram ℝ x) u v=‖(z v.val).1-(z u.val).1‖^2 := by
  rw [gap,gram_apply,gram_apply,gram_apply,H.vec,H.vec,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,norm_sub_sq_real]

lemma observation (i : ι) (m : ℝ) (u : Nodes ι n) :
    (gram ℝ x (G i) (V u)-gram ℝ x (G i) (V (rt n i))+
      m*(gram ℝ x (V (rt n i)) (V u)-gram ℝ x (V (rt n i)) (V (rt n i)))) =
      ⟪(d i).g+m • (d i).y,(z u.val).1-(d i).y⟫ := by
  simp only [gram_apply,H.g,H.y,H.vec u,inner_add_left,inner_sub_right,real_inner_smul_left]
  ring
end Rep
end Interp.FiniteGram
end PL01.Family

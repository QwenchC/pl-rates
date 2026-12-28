import Papers.Lift
import Family.IPMerge
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.GramMatrix
/-! Paper II §2. Realization with a prescribed, possibly singular block. -/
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

lemma rotate (x y : ι → E) (h : ∀ i j, ⟪x i,x j⟫=⟪y i,y j⟫)
    (s : Finset ι) : ∃ T : E ≃ₗᵢ[ℝ] E, ∀ i ∈ s, T (x i)=y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl _ _,by simp⟩
  | @insert k s _ ih =>
    obtain ⟨T,ht⟩ := ih
    let S := (ℝ ∙ (T (x k)-y k))ᗮ
    have hh := h k k
    simp only [real_inner_self_eq_norm_sq] at hh
    have hn : ‖T (x k)‖=‖y k‖ := by
      rw [T.norm_map]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
    refine ⟨T.trans S.reflection,fun i hi => ?_⟩
    change S.reflection (T (x i))=y i
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact reflection_sub hn
    rw [← ht i hi]
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left,inner_sub_right,
      T.inner_map_map,ht i hi,h i k,sub_self]

variable [Fintype J] {A : Matrix J J ℝ}

theorem realize (h : A.PosSemidef) :
    ∃ x : J → EuclideanSpace ℝ J, A=gram ℝ x ∧
      finrank ℝ (span ℝ (range x))=A.rank := by
  classical
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  let L := (EuclideanSpace.equiv J ℝ).symm.toLinearEquiv
  let x := L ∘ B.col
  refine ⟨x,?_,?_⟩
  · ext i j
    rw [gram_apply,EuclideanSpace.inner_eq_star_dotProduct]
    change (Bᴴ * B) i j = B.col j ⬝ᵥ star (B.col i)
    rw [dotProduct_comm]
    rfl
  change _ = (Bᴴ * B).rank
  rw [rank_conjTranspose_mul_self,rank_eq_finrank_span_cols,← L.finrank_map_eq,
    map_span,← Set.range_comp]
  rfl

theorem small [FiniteDimensional ℝ E] (x : J → E) :
    (gram ℝ x).rank ≤ finrank ℝ E := by
  rw [gram_eq_conjTranspose_mul (stdOrthonormalBasis ℝ E),rank_conjTranspose_mul_self]
  simpa using (Matrix.rank_le_card_height
    (Matrix.of fun i j => (stdOrthonormalBasis ℝ E).repr (x j) i))

theorem placed [FiniteDimensional ℝ E] (h : A.PosSemidef) (hr : A.rank ≤ finrank ℝ E) :
    ∃ x : J → E, A=gram ℝ x := by
  obtain ⟨x,rfl,hx⟩ := realize h
  let V := span ℝ (range x)
  obtain ⟨L⟩ := Lift.frame (D:=V) (E:=E) (hx.le.trans hr)
  let y (i : J) : V := ⟨x i,subset_span (mem_range_self _)⟩
  refine ⟨L ∘ y,?_⟩
  ext i j
  rw [gram_apply,gram_apply,Function.comp_apply,Function.comp_apply,L.inner_map_map]
  rfl
end Interp.FiniteGram
end PL01.Family

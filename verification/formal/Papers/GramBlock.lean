import Papers.GramAlign
import Family.IPDirect
/-! Alignment of the old vectors in a fixed space or an orthogonal extension. -/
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

variable [Fintype ι] [Fintype J] {A : Matrix J J ℝ}
variable {w : ι → E} {e : ι → J}

omit [Fintype J] in
lemma align {x : J → E} (ha : A=gram ℝ x)
    (h : ∀ i j, A (e i) (e j)=⟪w i,w j⟫) :
    ∃ y : J → E, A=gram ℝ y ∧ ∀ i, y (e i)=w i := by
  obtain ⟨T,hT⟩ := rotate (x ∘ e) w (fun i j => by rw [ha] at h;exact h i j) Finset.univ
  refine ⟨T ∘ x,?_,fun i => hT i (Finset.mem_univ _)⟩
  rw [ha]
  ext i j
  exact (T.inner_map_map (x i) (x j)).symm

lemma aligned [FiniteDimensional ℝ E] (hp : A.PosSemidef) (hr : A.rank ≤ finrank ℝ E)
    (h : ∀ i j, A (e i) (e j)=⟪w i,w j⟫) :
    ∃ y : J → E, A=gram ℝ y ∧ ∀ i, y (e i)=w i := by
  obtain ⟨x,hx⟩ := placed hp hr
  exact align hx h

def inc (D : Type v) [NormedAddCommGroup D] [InnerProductSpace ℝ D] :
    E →ₗᵢ[ℝ] WithLp 2 (E × D) where
  toFun x := WithLp.toLp 2 (x,0)
  map_add' _ _ := by apply (WithLp.ofLp_injective 2);simp
  map_smul' _ _ := by apply (WithLp.ofLp_injective 2);simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp

theorem extend_block [CompleteSpace E] {J : Type u} [Fintype J]
    {A : Matrix J J ℝ} {e : ι → J} (hp : A.PosSemidef)
    (h : ∀ i j, A (e i) (e j)=⟪w i,w j⟫) :
    ∃ (H : Host E) (y : J → H.V), A=gram ℝ y ∧ ∀ i, y (e i)=H.send (w i) := by
  obtain ⟨x,hx,_⟩ := realize hp
  let D := EuclideanSpace ℝ J
  let H : Host E := {V := WithLp 2 (E × D), send := inc D}
  refine ⟨H,align (x:=fun j => mix 1 (0:E) (x j)) ?_ ?_⟩
  · rw [hx]
    ext i j
    rw [gram_apply,gram_apply]
    change _ = ⟪WithLp.toLp 2 ((0:E), (1:ℝ) • x i), WithLp.toLp 2 ((0:E), (1:ℝ) • x j)⟫
    simp [WithLp.prod_inner_apply]
  intro i j
  rw [h]
  exact (H.send.inner_map_map _ _).symm
end Interp.FiniteGram
end PL01.Family

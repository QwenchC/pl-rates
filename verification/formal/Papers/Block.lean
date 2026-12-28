import Papers.GameUpper
/-! Orthogonal frame for a hidden plane and two observable curvature blocks. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open _root_.PL01.Family.Lift
variable {m n : ℕ} {p ℓ e Q r s h η : ℝ} {D : Smooth Plane} {v U Y : Plane}

abbrev Space (j : ℕ) := EuclideanSpace ℝ (Fin j)

structure Block (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m n : ℕ) where
  J : Plane →ₗᵢ[ℝ] E
  A : Space m →ₗᵢ[ℝ] E
  B : Space n →ₗᵢ[ℝ] E
  ja : ∀ x y, ⟪J x,A y⟫=0
  jb : ∀ x y, ⟪J x,B y⟫=0
  ab : ∀ x y, ⟪A x,B y⟫=0

open Submodule in
theorem block_exists (hd : 2+m+n ≤ finrank ℝ E) : Nonempty (Block E m n) := by
  obtain ⟨J⟩ := frame (E:=E) (D:=Plane) (by simpa [Plane] using (show 2 ≤ finrank ℝ E by omega))
  let P := J.toLinearMap.range
  have hP : finrank ℝ P ≤ 2 := by simpa [Plane] using J.toLinearMap.finrank_range_le
  obtain ⟨A,hA⟩ := hide (D:=Space m) P (by simp only [Space,finrank_euclideanSpace_fin]; omega)
  let S := A.toLinearMap.range
  have hS : finrank ℝ S ≤ m := by simpa [Space] using A.toLinearMap.finrank_range_le
  have hps := finrank_sup_add_finrank_inf_eq P S
  obtain ⟨B,hB⟩ := hide (D:=Space n) (P ⊔ S) (by simp only [Space,finrank_euclideanSpace_fin]; omega)
  refine ⟨J,A,B,fun x y => ?_,fun x y => ?_,fun x y => ?_⟩
  · rw [real_inner_comm,dual,hA (J x) ⟨x,rfl⟩,inner_zero_right]
  · rw [real_inner_comm,dual,hB _ (mem_sup_left (show J x ∈ P from ⟨x,rfl⟩)),inner_zero_right]
  · rw [real_inner_comm,dual,hB _ (mem_sup_right (show A x ∈ S from ⟨x,rfl⟩)),inner_zero_right]

def basis (K : Space n →ₗᵢ[ℝ] E) : Fin n → E := K ∘ (EuclideanSpace.basisFun (Fin n) ℝ)

omit [FiniteDimensional ℝ E] in
lemma basis_normal {a : E} {K : Space n →ₗᵢ[ℝ] E} (ha : ‖a‖=1)
    (hk : ∀ y, ⟪a,K y⟫=0) : Normal a (basis K) := by
  have ho : Orthonormal ℝ (basis K) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.comp_linearIsometry K
  exact ⟨ho,fun i => ⟨ha,ho.1 _,hk _⟩⟩

lemma mass_eq (K : Space n →ₗᵢ[ℝ] E) (x : E) : mass (basis K) x=‖project K x‖^2 := by
  simp only [mass,basis,Function.comp_apply,dual,EuclideanSpace.basisFun_inner,
    EuclideanSpace.real_norm_sq_eq]

end PL01.Family.Relative.OneQuery.Haar

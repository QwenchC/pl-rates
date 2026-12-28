import Family.Zigzag
/-! Extension of a smooth PL objective by the unit quadratic on the orthogonal
complement of an isometrically embedded subspace. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Lift
variable (J : D →ₗᵢ[ℝ] E)

def project : E →L[ℝ] D := J.toContinuousLinearMap.adjoint

lemma dual (x : E) (u : D) : ⟪J u,x⟫ = ⟪u,project J x⟫ :=
  (ContinuousLinearMap.adjoint_inner_right J.toContinuousLinearMap _ _).symm

@[simp] lemma back (u : D) : project J (J u) = u := by
  apply ext_inner_left ℝ
  intro v
  rw [← dual, J.inner_map_map]

def rest (x : E) := x - J (project J x)

lemma ortho (u : D) (x : E) : ⟪J u, rest J x⟫ = 0 := by
  rw [rest, inner_sub_right, dual, J.inner_map_map, sub_self]

lemma decompose (x : E) : ‖x‖^2 = ‖project J x‖^2 + ‖rest J x‖^2 := by
  rw [rest, norm_sub_sq_real, J.norm_map, real_inner_comm, dual, real_inner_self_eq_norm_sq]
  ring

lemma rest_sub (x y : E) : rest J (x-y) = rest J x - rest J y := by
  simp only [rest, map_sub]
  abel

lemma resdual (x y : E) : ⟪rest J x, y⟫ = ⟪rest J x, rest J y⟫ := by
  have h : ⟪rest J x,J (project J y)⟫ = 0 := by rw [real_inner_comm, ortho]
  simp only [rest] at h ⊢
  rw [inner_sub_right, h, sub_zero]

variable (F : Smooth D)

def extend : Smooth E where
  f x := F.f (project J x) + (1/2:ℝ) * (‖x‖^2 - ‖project J x‖^2)
  g x := J (F.g (project J x)) + rest J x
  grad x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have d := (project J).hasFDerivAt (x := x)
    have h := ((F.grad (project J x)).hasFDerivAt.comp x d).add
      (((hasFDerivAt_id x).norm_sq.sub d.norm_sq).const_mul (1/2:ℝ))
    convert h using 1
    all_goals try rfl
    ext u
    simp [rest,dual]
    ring
  lip x y := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [add_sub_add_comm, ← map_sub, ← rest_sub, norm_add_sq_real, ortho, J.norm_map,
      decompose J (x-y), map_sub]
    nlinarith only [sq_le_sq' ((neg_nonpos.mpr (norm_nonneg _)).trans (norm_nonneg _))
      (F.lip (project J x) (project J y))]

lemma value (x : E) : (extend J F).f x = F.f (project J x) + ‖rest J x‖^2/2 := by
  simp only [extend, decompose J x]
  ring

lemma gradient (x : E) : (extend J F).g x = J (F.g (project J x)) + rest J x := rfl

lemma supporting (x y : E) {κ : ℝ} (hc : κ ≤ 1)
    (h : F.f (project J x) + ⟪F.g (project J x),project J y-project J x⟫ +
      κ/2 * ‖project J y-project J x‖^2 ≤ F.f (project J y)) :
    (extend J F).f x + ⟪(extend J F).g x,y-x⟫ + κ/2 * ‖y-x‖^2 ≤ (extend J F).f y := by
  rw [value,value,gradient,inner_add_left,dual,resdual J x (y-x),decompose J (y-x),
    rest_sub,map_sub,inner_sub_right (𝕜:=ℝ) (rest J x),real_inner_self_eq_norm_sq]
  have hx := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg ‖rest J y-rest J x‖)
  rw [norm_sub_sq_real (rest J y),real_inner_comm (rest J x)] at hx ⊢
  linarith only [h,hx]

theorem admissible {p ℓ : ℝ} (H : Valid p ℓ) (A : Admissible F p ℓ) :
    Admissible (extend J F) p ℓ := by
  refine ⟨?_,fun x y => supporting J F _ _ (H.hl'.trans H.hp') (A.lower _ _),?_,?_⟩
  · intro x
    rw [value,gradient,norm_add_sq_real,ortho,J.norm_map]
    nlinarith only [A.pl (project J x),mul_nonneg (sub_nonneg.mpr H.hp') (sq_nonneg ‖rest J x‖)]
  · intro x
    rw [value]
    exact add_nonneg (A.nn _) (by positivity)
  · obtain ⟨u,hu⟩ := A.attains
    exact ⟨J u, by simp [value,rest,hu]⟩

end Lift
end PL01.Family

namespace PL01.Family.Lift
open Module Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

theorem frame (hd : finrank ℝ D ≤ finrank ℝ E) :
    Nonempty (D →ₗᵢ[ℝ] E) := by
  let b := stdOrthonormalBasis ℝ D
  let c := stdOrthonormalBasis ℝ E
  let i := Fin.castLE hd
  let T := b.toBasis.constr ℝ (c ∘ i)
  have he : T ∘ b = c ∘ i := by
    funext j
    change b.toBasis.constr ℝ _ (b.toBasis j) = _
    simp
  exact ⟨T.isometryOfOrthonormal (v := b.toBasis) b.orthonormal
    (by change Orthonormal ℝ (T ∘ b)
        rw [he]
        exact c.orthonormal.comp i (Fin.castLE_injective hd))⟩

variable [CompleteSpace E] [CompleteSpace D]

theorem hide (K : Submodule ℝ E)
    (hd : finrank ℝ K + finrank ℝ D ≤ finrank ℝ E) :
    ∃ J : D →ₗᵢ[ℝ] E, ∀ x ∈ K, project J x = 0 := by
  have he := K.finrank_add_finrank_orthogonal
  obtain ⟨T⟩ := frame (D := D) (E := Kᗮ) (by omega)
  let J := Kᗮ.subtypeₗᵢ.comp T
  refine ⟨J,fun x hx => ?_⟩
  apply ext_inner_left ℝ
  intro v
  rw [inner_zero_right,← dual, real_inner_comm]
  exact (T v).property x hx

theorem hide_one (x : E) (hd : 1 + finrank ℝ D ≤ finrank ℝ E) :
    ∃ J : D →ₗᵢ[ℝ] E, project J x = 0 := by
  have h : finrank ℝ (ℝ ∙ x) ≤ 1 := by
    by_cases hx : x = 0
    · subst x
      rw [span_zero_singleton,finrank_bot]
      norm_num
    exact (finrank_span_singleton hx).le
  obtain ⟨J,hJ⟩ := hide (D := D) (ℝ ∙ x) (by omega)
  exact ⟨J,hJ x (mem_span_singleton_self _)⟩

end PL01.Family.Lift

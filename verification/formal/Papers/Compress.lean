import Papers.AllGrid
/-! Paper II. Reduction to at most one dimension per sample, by projection onto the gradients. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Interp.Table
variable {n k : ℕ} {a m t : ℝ} {q : ℕ → ℝ}
variable {A : Fin (n+1) → Fin (n+1) → ℝ} {d : Fin (n+1) → Site E}
variable {Y : Fin (n+1) → ℕ → E} {X : Fin (n+1) → ℝ → E}


abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

omit [CompleteSpace E] in
lemma room [FiniteDimensional ℝ E] (h : Module.finrank ℝ E ≤ n+1) :
    Nonempty (E →ₗᵢ[ℝ] Coord n) := by
  let b := stdOrthonormalBasis ℝ E
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  let w := ⇑e ∘ Fin.castLE h
  let L := b.toBasis.constr ℝ w
  have he : ⇑L ∘ ⇑b.toBasis = w := funext (fun i => b.toBasis.constr_basis ℝ w i)
  exact ⟨L.isometryOfOrthonormal (v := b.toBasis) b.orthonormal
    (by rw [he];exact e.orthonormal.comp _ (Fin.castLE_injective h))⟩

structure Preserves (d : Fin (n+1) → Site E) (L : E →ₗ[ℝ] D) : Prop where
  contraction : ∀ x, ‖L x‖ ≤ ‖x‖
  dual : ∀ i x, ⟪L (d i).g,L x⟫ = ⟪(d i).g,x⟫

omit [CompleteSpace E] in
lemma shrink (d : Fin (n+1) → Site E) : ∃ L : E →ₗ[ℝ] Coord n, Preserves d L := by
  let g := fun i => (d i).g
  let K := Submodule.span ℝ (range g)
  have h : Module.finrank ℝ K ≤ n+1 := by
    exact (finrank_range_le_card (R := ℝ) g).trans (Fintype.card_fin _).le
  let _ : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (finite_range g)
  obtain ⟨B⟩ := room h
  refine ⟨B.toLinearMap.comp K.orthogonalProjectionOnto.toLinearMap,⟨?_,?_⟩⟩
  · intro x
    change ‖B (K.orthogonalProjectionOnto x)‖ ≤ _
    rw [B.norm_map]
    exact K.norm_orthogonalProjectionOnto_apply_le x
  · intro i x
    let u : K := ⟨g i, Submodule.subset_span (mem_range_self _)⟩
    change ⟪B (K.orthogonalProjectionOnto (u:E)),B (K.orthogonalProjectionOnto x)⟫ = _
    rw [B.inner_map_map,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

variable {L : E →ₗ[ℝ] D}

def imageSite (L : E →ₗ[ℝ] D) (s : Site E) : Site D := ⟨L s.x,s.val,L s.g⟩

omit [CompleteSpace E] [CompleteSpace D] in
lemma Preserves.rest (P : Preserves d L) (i : Fin (n+1)) :
    (imageSite L (d i)).rest = (d i).rest := by
  have he := P.dual i (d i).g
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  simp only [Site.rest,imageSite,he]

omit [CompleteSpace E] [CompleteSpace D] in
lemma Preserves.wall (P : Preserves d L) (hm : m ≤ 0) (i : Fin (n+1)) (x : E) :
    (imageSite L (d i)).test m (L x) ≤ (d i).test m x := by
  rw [Site.test,P.rest,Site.test]
  change _ + ⟪L (d i).g,L x-(L (d i).x-L (d i).g)⟫ - m/2*‖L x-(L (d i).x-L (d i).g)‖^2 ≤ _
  rw [← map_sub,← map_sub,P.dual]
  unfold Site.y
  exact sub_le_sub_left (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (norm_nonneg _) (P.contraction _) 2) (by linarith)) _

omit [CompleteSpace E] [CompleteSpace D] in
lemma project_walk (P : Preserves d L) (hm : m≤0) (W : Walks a m d X) :
    Walks a m (fun i => imageSite L (d i)) (fun i u => L (X i u)) := by
  refine ⟨fun i => by rw [P.rest];exact W.nn i,?_,?_,?_,fun h i j => by rw [W.common h i j]⟩
  · intro i
    simp [W.tip,Site.y,imageSite]
  · intro i u hu v hv
    rw [← map_sub,Site.radius,P.rest]
    exact (P.contraction _).trans (W.travel i u hu v hv)
  · intro i u hu j
    rw [P.rest]
    exact (P.wall hm j _).trans (W.test i u hu j)

omit [CompleteSpace E] [CompleteSpace D] in
lemma project_table (H : Matches A d) (L : E →ₗ[ℝ] D) :
    Matches A (fun i => imageSite L (d i)) := by
  intro i
  simp only [imageSite,H i,map_sub,map_sum,map_smul]

theorem compressed (ha : 0<a) (hm : m≤0) (hs : 0≤a+m) {r : ℝ} :
    r ∈ trueSet A a m ↔ ∃ (f : Fin (n+1) → Site (Coord n)) (X : Fin (n+1) → ℝ → Coord n),
      Matches A f ∧ (f 0).x=0 ∧ (f 0).val=1 ∧ Walks a m f X ∧ r=(f (Fin.last n)).val := by
  constructor
  · rintro ⟨V,_,_,_,f,F,h,hx,hv,hg,rfl⟩
    obtain ⟨Y,hY⟩ := (walks_iff ha hm hs f).mp ⟨F,hg⟩
    obtain ⟨L,hL⟩ := shrink f
    exact ⟨_,_,project_table h L,by simp [imageSite,hx],hv,project_walk hL hm hY,rfl⟩
  · rintro ⟨f,Y,h,hx,hv,hg,rfl⟩
    obtain ⟨F,hF⟩ := (walks_iff ha hm hs f).mpr ⟨Y,hg⟩
    exact ⟨Coord n,_,_,_,f,F,h,hx,hv,hF,rfl⟩

end Interp.Table
end PL01.Family

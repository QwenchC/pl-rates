import Papers.TraceWait
/-! Finite labels for all effective walls, independent of the chosen
trajectory and of the relaxation. Signed affine combinations suffice for
uniqueness. Positivity comes from the original uncompressed weights. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
open Module Submodule
open scoped Classical
variable {I : Finset ι} {A B : E × ℝ}

def Arena.count (_P : Arena E ι) [FiniteDimensional ℝ E] :=
  ∑ j ∈ Finset.Icc 1 (min (finrank ℝ E) (Fintype.card ι)), Nat.choose (Fintype.card ι) j

def Arena.tags (_P : Arena E ι) [FiniteDimensional ℝ E] : Finset (Finset ι) :=
  (Finset.Icc 1 (min (finrank ℝ E) (Fintype.card ι))).biUnion
    (fun j => (Finset.univ : Finset ι).powersetCard j)

structure Determines (P : Arena E ι) (I : Finset ι) (A : E × ℝ) : Prop where
  affine : ∀ z : E, ∀ k d : ℝ, (∀ i ∈ I, ⟪P.c i,z⟫+k*P.d i=d) → ⟪A.1,z⟫+k*A.2=d
  forced : ∀ i ∈ I, ⟪P.c i,A.1⟫+(-P.l)*P.d i=‖A.1‖^2+(-P.l)*A.2
  meet : ∃ y : E, ∀ i ∈ I, ⟪P.c i,y⟫+1*P.d i=⟪A.1,y⟫+1*A.2

omit [Fintype ι] in
lemma Determines.unique (h : Determines P I A) (g : Determines P I B) : A=B := by
  have h1 := h.affine _ _ _ g.forced
  have h2 := g.affine _ _ _ h.forced
  rw [real_inner_comm] at h2
  have he : ‖A.1-B.1‖^2=0 := by rw [norm_sub_sq_real];linarith
  have h3 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))
  obtain ⟨y,hy⟩ := h.meet
  have h4 := g.affine _ _ _ hy
  rw [h3] at h4
  exact Prod.ext h3 (by linarith)

def Arena.pick (P : Arena E ι) (I : Finset ι) : E × ℝ :=
  if h : ∃ A, Determines P I A then h.choose else 0

variable [FiniteDimensional ℝ E]
def Arena.faces (P : Arena E ι) : Finset (E × ℝ) := P.tags.image P.pick

lemma Arena.limit (P : Arena E ι) : P.faces.card ≤ P.count := by
  apply (Finset.card_image_le).trans
  apply Finset.card_biUnion_le.trans
  simp [Arena.count]

lemma Determines.mem (h : Determines P I A) (hp : 0 < I.card)
    (hd : I.card ≤ finrank ℝ E) : A ∈ P.faces := by
  have hi : I ∈ P.tags := Finset.mem_biUnion.mpr ⟨I.card,
    Finset.mem_Icc.mpr ⟨hp,le_min hd (Finset.card_le_univ _)⟩,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
  apply Finset.mem_image.mpr
  refine ⟨I,hi,?_⟩
  unfold Arena.pick
  split
  · next he => exact he.choose_spec.unique h
  exact False.elim (by rename_i he;exact he ⟨_,h⟩)

lemma basis_select (N : ι → E) (S : Set ι) (hy : y ∈ span ℝ (N '' S)) :
    ∃ I : Finset ι, (↑I : Set ι) ⊆ S ∧ I.card ≤ finrank ℝ E ∧
      ∃ r : ι → ℝ, ∑ i ∈ I,r i • N i=y := by
  obtain ⟨J,hj,_,hs,hi⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℝ N)
    (Set.empty_subset S)
  refine ⟨J.toFinset,by simpa,?_,(mem_span_image_finset_iff_exists_fun' ℝ).mp ?_⟩
  · rw [Set.toFinset_card]
    exact LinearIndependent.fintype_card_le_finrank hi
  rw [Set.coe_toFinset];exact span_le.mpr hs hy

end PL01.Family.Interp.Billiard

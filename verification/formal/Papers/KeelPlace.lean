import Papers.KeelSpan
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}

def Models (M : Mat N) (G : Ix N → E) (n : ℕ) :=
  ∀ i≤ n,∀ j≤ n,lift M i j=⟪spread G i,spread G j⟫

omit [FiniteDimensional ℝ E] in
lemma full_model (K : Gram M G) (n : ℕ) : Models M G n := fun _ _ _ _ => K _ _

lemma complete (hM : Positive M) (hE : N+1≤finrank ℝ E)
    (h : Models M G n) :
    ∃ H : Ix N → E, Gram M H ∧ ∀ i≤ n, spread H i=spread G i := by
  have he := (Matrix.rank_le_card_height (Matrix.of M)).trans
    (show Fintype.card (Ix N)≤finrank ℝ E by simpa only [Ix,Fintype.card_fin] using hE)
  obtain ⟨U,hU⟩ := Interp.FiniteGram.placed hM.posSemidef he
  have hu : Gram M U := fun i j => congrArg (fun A => A i j) hU
  have hx : ∀ i j : Fin (n+1),⟪spread U i.val,spread U j.val⟫=
      ⟪spread G i.val,spread G j.val⟫ :=
    fun i j => (full_model hu n _ (Nat.le_of_lt_succ i.isLt) _ (Nat.le_of_lt_succ j.isLt)).symm.trans
      (h _ (Nat.le_of_lt_succ i.isLt) _ (Nat.le_of_lt_succ j.isLt))
  obtain ⟨T,hT⟩ := Interp.FiniteGram.rotate (fun i : Fin (n+1) => spread U i.val)
    (fun i => spread G i.val) hx Finset.univ
  refine ⟨fun i => T (U i),fun i j => ?_,fun i hi => hT ⟨i,by omega⟩ (Finset.mem_univ _)⟩
  dsimp only
  rw [T.inner_map_map,hu]

omit [FiniteDimensional ℝ E] in
lemma independent (hM : Positive M) (K : Gram M G) : LinearIndependent ℝ G := by
  have hm : Matrix.of M=Matrix.gram ℝ G := Matrix.ext K
  unfold Positive at hM
  rw [hm] at hM
  exact Matrix.posDef_gram_iff_linearIndependent.mp hM

lemma orient (he : e∈Pᗮ) (hn : ‖e‖=1) (hx : x∉P) :
    ∃ y∈P,∃ a : ℝ,0<a ∧ ‖x‖=‖y+a • e‖ ∧ ∀ v∈P,⟪x,v⟫=⟪y+a • e,v⟫ := by
  let y := P.starProjection x
  have hy : y∈P := (P.orthogonalProjectionOnto x).2
  have hu : x-y∈Pᗮ := sub_starProjection_mem_orthogonal _
  have hp := norm_pos_iff.mpr (show x-y≠0 from sub_ne_zero.mpr
    (fun h => hx (h.symm ▸ hy)))
  refine ⟨y,hy,‖x-y‖,hp,?_,?_⟩
  · have h₀ := (P.mem_orthogonal' _).mp hu _ hy
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at h₀
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real,real_inner_smul_right,(P.mem_orthogonal _).mp he _ hy,norm_smul,hn,
      Real.norm_eq_abs,abs_of_pos hp,mul_one,norm_sub_sq_real]
    linarith only [h₀]
  intro v hv
  rw [inner_add_left,real_inner_smul_left,(P.mem_orthogonal' _).mp he v hv,mul_zero,add_zero]
  exact sub_eq_zero.mp (by rw [←inner_sub_left];exact (P.mem_orthogonal' _).mp hu v hv)

end PL01.Family.Coin.Fixed.Core.Star.Play

import Papers.FreeCoordinate
/-! Removing one revealed coordinate, including a formula for the new projector. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}

open Submodule Sphere
variable {u v x y b w g : E} {F : Smooth E} {τ z c q : ℝ}

variable {K H J : Submodule ℝ E} {T S : Rot E}

abbrev Proj (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E
def dropAxis (P : Proj E) (u : E) : Proj E := P-(innerSL ℝ u).smulRight u
def trim (K : Submodule ℝ E) (u : E) := K ⊓ (ℝ ∙ u)ᗮ

omit [MeasurableSpace E] [BorelSpace E] in
lemma trim_cont : Continuous (fun t : Proj E × E => dropAxis t.1 t.2) := by
  apply continuous_clm_apply.mpr
  intro y
  change Continuous (fun t : Proj E × E => t.1 y-⟪t.2,y⟫ • t.2)
  exact (continuous_fst.clm_apply continuous_const).sub
    ((continuous_snd.inner continuous_const).smul continuous_snd)

lemma drop_meas {P : A → Proj E} {u : A → E} (hp : Measurable P) (hu : Measurable u) :
    Measurable (fun a => dropAxis (P a) (u a)) := trim_cont.measurable.comp (hp.prodMk hu)

lemma eval_meas {P : A → Proj E} {u : A → E} (hp : Measurable P) (hu : Measurable u) :
    Measurable (fun a => P a (u a)) :=
  (show Continuous (fun v : Proj E × E => v.1 v.2) from
    continuous_fst.clm_apply continuous_snd).measurable.comp (hp.prodMk hu)

omit [MeasurableSpace E] [BorelSpace E]

section
omit [FiniteDimensional ℝ E]
lemma mem_trim : x ∈ trim K u ↔ x ∈ K ∧ ⟪x,u⟫=0 :=
  and_congr_right fun _ => mem_orthogonal_singleton_iff_inner_left

lemma axis_excluded (K : Submodule ℝ E) (u : E) : u ∈ (trim K u)ᗮ :=
  fun _ h => (mem_trim.mp h).2

lemma trim_le (K : Submodule ℝ E) (u : E) : trim K u ≤ K := inf_le_left

end
lemma trim_rank (hu : u ∈ K) (h0 : u≠0) :
    finrank ℝ (trim K u)+1=finrank ℝ K := by
  have hlt : trim K u < K := lt_of_le_not_ge (trim_le _ _) (by
    intro h
    have he := (mem_trim.mp (h hu)).2
    exact h0 (inner_self_eq_zero.mp he))
  have h1 := finrank_lt_finrank_of_lt hlt
  have h2 := finrank_sup_add_finrank_inf_eq K (ℝ ∙ u)ᗮ
  have h3 := (K ⊔ (ℝ ∙ u)ᗮ).finrank_le
  have h4 := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton h0] at h4
  unfold trim at *
  omega

lemma drop_eq (hu : u ∈ K) (h1 : ‖u‖=1) :
    dropAxis K.starProjection u=(trim K u).starProjection := by
  ext x
  change K.starProjection x-⟪u,x⟫ • u=_
  have h2 : ⟪u,K.starProjection x⟫=⟪u,x⟫ := by
    have h := (sub_starProjection_mem_orthogonal (K:=K) x) u hu
    rw [inner_sub_right] at h
    exact (sub_eq_zero.mp h).symm
  symm
  apply eq_starProjection_of_mem_orthogonal
  · apply mem_trim.mpr
    refine ⟨K.sub_mem (K.starProjection_apply_mem _) (K.smul_mem _ hu),?_⟩
    rw [real_inner_comm,inner_sub_right,h2,real_inner_smul_right,real_inner_self_eq_norm_sq,h1]
    ring
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  exact (trim K u)ᗮ.add_mem (orthogonal_le (trim_le _ _) (sub_starProjection_mem_orthogonal x))
    ((trim K u)ᗮ.smul_mem _ (axis_excluded _ _))

lemma comm_proj (S : free K) (x : E) :
    K.starProjection (act (S:Rot E) x)=act (S:Rot E) (K.starProjection x) := by
  apply eq_starProjection_of_mem_orthogonal (free_preserves S (K.starProjection_apply_mem _))
  rw [← map_sub,free_fixed S (sub_starProjection_mem_orthogonal _)]
  exact sub_starProjection_mem_orthogonal _

end PL01.Family.Relative.OneQuery.Haar.Many

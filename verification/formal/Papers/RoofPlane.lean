import Papers.FixedResistance
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

lemma proj_mem (P : Submodule ℝ E) (x : E) : P.starProjection x ∈ P :=
  (P.orthogonalProjectionOnto x).property

lemma proj_zero (hx : x ∈ Pᗮ) : P.starProjection x=0 := by
  apply eq_starProjection_of_mem_of_inner_eq_zero P.zero_mem
  intro w hw
  rw [sub_zero]
  exact (P.mem_orthogonal' _).mp hx w hw

lemma component (he : e ∈ P) (x : E) : ⟪e,P.starProjection x⟫=⟪e,x⟫ := by
  have h := (P.mem_orthogonal _).mp (sub_starProjection_mem_orthogonal x) e he
  rw [inner_sub_right] at h
  exact (sub_eq_zero.mp h).symm

omit [FiniteDimensional ℝ E] in
lemma polar (he : e ∈ P) (hx : x ∈ Pᗮ) : ⟪e,x⟫=0 := (P.mem_orthogonal _).mp hx e he

omit [FiniteDimensional ℝ E] in
lemma pyth (hz : Z ∈ P) (hx : x ∈ Pᗮ) : ‖Z+x‖^2=‖Z‖^2+‖x‖^2 := by
  rw [norm_add_sq_real,polar hz hx];ring

def extend (P : Submodule ℝ E) (e : E) := P ⊔ ℝ ∙ e

lemma extended (he : e ∈ Pᗮ) (hn : ‖e‖=1) (x : E) :
    (extend P e).starProjection x=P.starProjection x+⟪e,x⟫ • e := by
  apply eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.add_mem _ (mem_sup_left (proj_mem _ _))
      (mem_sup_right (Submodule.smul_mem _ _ (mem_span_singleton_self _))))
  intro w hw
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
  rw [←sub_sub,inner_add_right,real_inner_smul_right,inner_sub_left,
    (P.mem_orthogonal' _).mp (sub_starProjection_mem_orthogonal x) _ hy,
    real_inner_smul_left,(P.mem_orthogonal' _).mp he _ hy,inner_sub_left,
    inner_sub_left,polar (proj_mem _ _) he,real_inner_smul_left,real_inner_self_eq_norm_sq,
    hn,real_inner_comm e x]
  ring

lemma extend_rank (P : Submodule ℝ E) (e : E) :
    finrank ℝ (extend P e) ≤ finrank ℝ P+1 := by
  unfold extend
  have := finrank_sup_add_finrank_inf_eq P (ℝ ∙ e)
  have := one_dim e
  omega

end PL01.Family.Oracle.Ill.Roof

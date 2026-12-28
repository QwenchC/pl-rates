import Papers.ShaleAngles
open Real Set Filter MeasureTheory Module Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Hidden
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many _root_.PL01.Family.Lift
variable {i j l n k d : ℕ} {p b c t r s h ε δ γ α τ ν : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K H L : Submodule ℝ E} {x y z w u v : E} {G : Smooth E}
variable {F : Smooth Base} {A B : Base} {J : Base →ₗᵢ[ℝ] E}
open Trails.Arc.Shield

def lock (x y : E) := ((ℝ ∙ x)⊔(ℝ ∙ y))ᗮ

def after (K : Submodule ℝ E) (x y : E) := ((Kᗮ⊔(ℝ ∙ x))⊔(ℝ ∙ y))ᗮ

omit [FiniteDimensional ℝ E] in
lemma lock_x (x y : E) : x∈(lock x y)ᗮ := by
  rw [lock,orthogonal_orthogonal]
  exact Submodule.mem_sup_left (mem_span_singleton_self _)
omit [FiniteDimensional ℝ E] in
lemma lock_y (x y : E) : y∈(lock x y)ᗮ := by
  rw [lock,orthogonal_orthogonal]
  exact Submodule.mem_sup_right (mem_span_singleton_self _)

lemma after_le (K : Submodule ℝ E) (x y : E) : after K x y≤K := by
  conv_rhs => rw [←orthogonal_orthogonal K]
  exact orthogonal_le (le_trans le_sup_left le_sup_left)
lemma after_x (K : Submodule ℝ E) (x y : E) : x∈(after K x y)ᗮ := by
  rw [after,orthogonal_orthogonal]
  exact Submodule.mem_sup_left (Submodule.mem_sup_right (mem_span_singleton_self _))
lemma after_y (K : Submodule ℝ E) (x y : E) : y∈(after K x y)ᗮ := by
  rw [after,orthogonal_orthogonal]
  exact Submodule.mem_sup_right (mem_span_singleton_self _)

lemma rank_lock (x y : E) : finrank ℝ E ≤ finrank ℝ (lock x y)+2 := by
  have h (x : E) : finrank ℝ (ℝ ∙ x)≤1 := by
    by_cases he : x=0
    · rw [he,span_zero_singleton,finrank_bot];omega
    exact (finrank_span_singleton he).le
  have hx := h x
  have hy := h y
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ x) (ℝ ∙ y)
  have h₂ := ((ℝ ∙ x)⊔(ℝ ∙ y)).finrank_add_finrank_orthogonal
  unfold lock
  omega

omit [FiniteDimensional ℝ E] in
lemma decompose_axis (x y : E) (hz : z∈(lock x y)ᗮ) :
    ∃ a b : ℝ,z=a • x+b • y := by
  rw [lock,orthogonal_orthogonal,Submodule.mem_sup] at hz
  obtain ⟨u,hu,v,hv,rfl⟩ := hz
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hv
  exact ⟨a,b,rfl⟩

lemma lock_data (x y : E) :
    ∃ a b : ℝ,y=a • J A+b • x+(lock (J A) x).starProjection y := by
  obtain ⟨a,b,h⟩ := decompose_axis _ _ (sub_starProjection_mem_orthogonal
    (K:=lock (J A) x) y)
  exact ⟨a,b,sub_eq_iff_eq_add.mp h⟩

lemma undo (x : E) (hz : z∈(after (lock (J A) x) y (J B))ᗮ) :
    ∃ a b c d : ℝ,z=a • J A+b • x+c • (lock (J A) x).starProjection y+d • J B := by
  rw [after,orthogonal_orthogonal,Submodule.mem_sup] at hz
  obtain ⟨u,hu,v,hv,rfl⟩ := hz
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hv
  obtain ⟨i,hi,j,hj,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hj
  obtain ⟨a,b,rfl⟩ := decompose_axis _ _ hi
  obtain ⟨α,β,e⟩ := lock_data (A:=A) (J:=J) x y
  refine ⟨a+c*α,b+c*β,c,d,?_⟩
  conv_lhs => rw [e]
  module

end PL01.Family.Coin.Noise.OracleGame.Hidden

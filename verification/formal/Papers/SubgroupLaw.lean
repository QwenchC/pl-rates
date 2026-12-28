import Papers.UnitUpper
/-! Orthogonal changes of frame leaving the revealed coordinates fixed.
Two nested averages will replace conditioning on a point observation. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}

open Submodule Sphere
variable {u v x y b w g : E} {F : Smooth E} {τ z c q : ℝ}

variable {K H J : Submodule ℝ E} {T S : Rot E}


def free (K : Submodule ℝ E) : Subgroup (Rot E) where
  carrier := {T | ∀ x ∈ Kᗮ, act T x=x}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro T S ht hs z hz
    rw [act_mul,hs z hz,ht z hz]
  inv_mem' := by
    intro T ht z hz
    rw [act_inv]
    exact (act T).symm_apply_eq.mpr (ht z hz).symm

lemma free_closed (K : Submodule ℝ E) : IsClosed ((free K) : Set (Rot E)) := by
  have he : (free K : Set (Rot E))=⋂ x : Kᗮ, {T : Rot E | act T x=x} := by
    ext T
    simp only [mem_iInter,mem_ofPred_eq]
    exact ⟨fun h x => h x x.property,fun h x hx => h ⟨x,hx⟩⟩
  rw [he]
  exact isClosed_iInter fun _ => isClosed_eq (cont_act continuous_id continuous_const) continuous_const

scoped instance compactFree (K : Submodule ℝ E) : CompactSpace (free K) :=
  isCompact_iff_compactSpace.mp (free_closed K).isCompact

def hold (K : Submodule ℝ E) (x : E) : Subgroup (Rot E) := free K ⊓ fix x

scoped instance compactHold (K : Submodule ℝ E) (x : E) : CompactSpace (hold K x) := by
  apply (isCompact_iff_compactSpace (s:=(hold K x : Set (Rot E)))).mp
  have h : IsClosed (fix x : Set (Rot E)) :=
    isClosed_eq (cont_act continuous_id continuous_const) continuous_const
  exact ((free_closed K).inter h).isCompact

lemma holds (V : hold K x) : act (V:Rot E) x=x := V.property.2
lemma free_fixed (R : free K) (hx : x ∈ Kᗮ) : act (R:Rot E) x=x := R.property _ hx

lemma free_preserves (R : free K) (hx : x ∈ K) : act (R:Rot E) x ∈ K := by
  apply (orthogonal_orthogonal K).le
  intro z hz
  rw [← free_fixed R hz,LinearIsometryEquiv.inner_map_map]
  exact (show x ∈ Kᗮᗮ by rwa [orthogonal_orthogonal]) z hz

lemma subgroup_le (h : H ≤ K) : free H ≤ free K :=
  fun _ hR z hz => hR z (orthogonal_le h hz)

lemma conjugate (R : free K) (h : H ≤ K) (hx : act (R:Rot E) x ∈ Hᗮ)
    (L : free H) : ∃ V : hold K x, (L:Rot E)*R=R*(V:Rot E) := by
  have hL := subgroup_le h L.property
  have hf : (R:Rot E)⁻¹*L*R ∈ hold K x := by
    refine ⟨(free K).mul_mem ((free K).mul_mem ((free K).inv_mem R.property) hL) R.property,?_⟩
    change act _ x=x
    rw [act_mul,act_mul,free_fixed L hx,act_inv,LinearIsometryEquiv.symm_apply_apply]
  exact ⟨⟨_,hf⟩,by simp [mul_assoc]⟩

end PL01.Family.Relative.OneQuery.Haar.Many

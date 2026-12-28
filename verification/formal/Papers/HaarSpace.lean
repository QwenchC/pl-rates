import Papers.CallGain
/-! Paper V §8. The orthogonal group of a real finite-dimensional space and
the compact subgroup fixing an arbitrary vector. Normalized Haar probabilities. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


open Metric

abbrev Rot (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :=
  ↥(unitary (E →L[ℝ] E))

def act (T : Rot E) : E ≃ₗᵢ[ℝ] E := Unitary.linearIsometryEquiv T
def pack (A : E ≃ₗᵢ[ℝ] E) : Rot E := Unitary.linearIsometryEquiv.symm A

@[simp] lemma act_pack (A : E ≃ₗᵢ[ℝ] E) : act (pack A) = A :=
  Unitary.linearIsometryEquiv.apply_symm_apply A

lemma act_mul (T S : Rot E) (x : E) : act (T*S) x=act T (act S x) := rfl
lemma act_inv (T : Rot E) : act T⁻¹ = (act T).symm :=
  map_inv Unitary.linearIsometryEquiv T

lemma cont_act {X : Type*} [TopologicalSpace X] {T : X → Rot E} {f : X → E}
    (h : Continuous T) (hf : Continuous f) : Continuous (fun x => act (T x) (f x)) :=
  h.subtype_val.clm_apply hf

lemma meas_act {X : Type*} [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E]
    {T : X → Rot E} {f : X → E}
    (h : Measurable T) (hf : Measurable f) : Measurable (fun x => act (T x) (f x)) :=
  (cont_act (T:=fun p : Rot E × E => p.1) continuous_fst continuous_snd).measurable.comp
    (h.prodMk hf)

scoped instance compactRot : CompactSpace (Rot E) := by
  apply (isCompact_iff_compactSpace (s:=(unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)))).mp
  apply (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset
  · exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  intro g hg
  rw [mem_closedBall,dist_zero_right]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  exact (Unitary.norm_map (𝕜:=ℝ) (H:=E) ⟨g,hg⟩ x).le.trans (one_mul _).symm.le

def fix (x : E) : Subgroup (Rot E) where
  carrier := {T | act T x=x}
  one_mem' := rfl
  mul_mem' := by
    intro T S h1 h2
    change act T (act S x)=x
    exact (congrArg (act T) h2).trans h1
  inv_mem' := by
    intro T h
    change (act T).symm x=x
    exact (act T).symm_apply_eq.mpr (Eq.symm h)

scoped instance compactFix (x : E) : CompactSpace (fix x) := by
  apply (isCompact_iff_compactSpace (s:=((fix x) : Set (Rot E)))).mp
  exact (isClosed_eq (cont_act continuous_id (continuous_const (y:=x))) continuous_const).isCompact

section
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

def law : Measure G :=
  Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts G)

instance probability : IsProbabilityMeasure (law G) := ⟨Measure.haarMeasure_self⟩
instance invariant : Measure.IsHaarMeasure (law G) := by unfold law;infer_instance

instance rightInvariant [SecondCountableTopology G] : (law G).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have := Measure.isHaarMeasure_map_mul_right (law G) g
    have h : IsProbabilityMeasure ((law G).map (· * g)) :=
      ⟨by rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ,preimage_univ,measure_univ]⟩
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

end


end PL01.Family.Relative.OneQuery.Haar

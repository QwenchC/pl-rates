import Papers.Ordinary
/-! Local Lipschitz rules and interval calculus, including vector-valued constants. -/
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

def Regular {D : Type*} [PseudoEMetricSpace D] (f : ℝ → D) (a b : ℝ) :=
  ∃ K, LipschitzOnWith K f (Icc a b)

namespace Regular
variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : ℝ → D} {g : ℝ → F}
omit [NormedSpace ℝ D] [NormedSpace ℝ F] in
lemma pair (hf : Regular f a b) (hg : Regular g a b) :
    Regular (fun t => (f t,g t)) a b := by
  obtain ⟨_,hf⟩ := hf;obtain ⟨_,hg⟩ := hg
  exact ⟨_,hf.prodMk hg⟩

lemma compose (hf : Regular f a b) (G : D → F)
    (hg : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 G (f t)) : Regular (fun t => G (f t)) a b := by
  obtain ⟨k,hf⟩ := hf
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
  intro t ht
  obtain ⟨m,u,hu,he⟩ := (hg t ht).exists_lipschitzOnWith
  refine ⟨m*k,Icc a b ∩ f ⁻¹' u,inter_mem self_mem_nhdsWithin (hf.continuousOn t ht hu),
    he.comp (hf.mono inter_subset_left) ?_⟩
  exact fun _ h => h.2

omit [NormedSpace ℝ D] in
lemma sub (hf : Regular f a b) (hs : a ≤ s) (ht : t ≤ b) : Regular f s t := by
  obtain ⟨k,hk⟩ := hf;exact ⟨k,hk.mono (Icc_subset_Icc hs ht)⟩

omit [NormedSpace ℝ D] in
lemma cont (hf : Regular f a b) : ContinuousOn f (Icc a b) := hf.choose_spec.continuousOn

lemma constant (hf : Regular f a b) (hab : a ≤ b)
    (he : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt f 0 t) : f a=f b := by
  have hac : AbsolutelyContinuousOnInterval f a b := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K:=hf.choose)
    rw [uIcc_of_le hab];exact hf.choose_spec
  obtain ⟨_,h⟩ := hac.const_of_ae_hasDerivAt_zero (by rw [uIcc_of_le hab];exact ae_on he)
  exact (h _ left_mem_uIcc).trans (h _ right_mem_uIcc).symm

lemma increase (hf : Regular L a b) (h : ∀ᵐ t : ℝ, t ∈ Ioo a b → 0 ≤ deriv L t) :
    MonotoneOn L (Icc a b) := by
  intro s hs t ht hst
  exact nondec (hf.sub hs.1 ht.2).choose_spec hst
    (h.mono fun _ hu hv => hu (Ioo_subset_Ioo hs.1 ht.2 hv))

lemma decrease (hf : Regular L a b) (h : ∀ᵐ t : ℝ, t ∈ Ioo a b → deriv L t ≤ 0) :
    AntitoneOn L (Icc a b) := by
  intro s hs t ht hst
  exact noninc (hf.sub hs.1 ht.2).choose_spec hst
    (h.mono fun _ hu hv => hu (Ioo_subset_Ioo hs.1 ht.2 hv))
end Regular

end PL01.Family.Interp.Billiard

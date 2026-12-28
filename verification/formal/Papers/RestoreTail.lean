import Papers.TraceScale
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Link
variable (L : Link κ κ' b)

def cut (D : Tail E κ' r) : Tail E κ r where
  C := L.restore D.C
  N := D.N
  T := D.T
  inV := D.inV
  unit := D.unit
  angle u hu := L.cones.symm ▸ D.angle u hu
  slope := by
    change ⟪D.C.q D.N-κ.m • b • (D.C.data D.N).1,D.T⟫ = -(r^D.N)
    rw [smul_smul,mul_comm κ.m,← L.m,D.slope]

lemma dur (D : Tail E κ' r) : (L.cut D).dur=b*D.dur := by
  change r^D.N/κ.a=b*(r^D.N/κ'.a)
  have hb := L.pos
  have ha := κ.ha
  rw [L.a]
  field_simp

lemma end_at (D : Tail E κ' r) : (L.cut D).endPt=b • D.endPt := by
  rw [Tail.endPt,Tail.endPt,L.dur,smul_add,smul_smul]
  rfl

variable [FiniteDimensional ℝ E]
lemma subset (S : Segments E κ' r) : (L.restore S).K ⊆ pack b '' S.K := by
  refine closure_minimal ?_ (S.compact_K.image (pack_cont b)).isClosed
  intro u hu
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  obtain ⟨v,hv,rfl⟩ : u∈pack b '' S.block i := hi
  exact ⟨v,subset_closure (mem_iUnion.mpr ⟨i,hv⟩),rfl⟩

lemma cut_subset (D : Tail E κ' r) : (L.cut D).K ⊆ pack b '' D.K := by
  intro u hu
  rcases hu with hu|hu
  · obtain ⟨v,hv,rfl⟩ := L.subset D.C hu.1
    exact ⟨v,Or.inl ⟨hv,hu.2⟩,rfl⟩
  obtain ⟨t,ht,rfl⟩ := hu
  obtain ⟨t',rfl⟩ : ∃ t', t=b*t' := ⟨t/b,(mul_div_cancel₀ _ L.pos.ne').symm⟩
  change b*t'∈Icc 0 (L.cut D).dur at ht
  rw [L.dur] at ht
  refine ⟨D.edge.sample t',Or.inr (mem_image_of_mem _ ?_),?_⟩
  · exact ⟨nonneg_of_mul_nonneg_right ht.1 L.pos,(mul_le_mul_iff_right₀ L.pos).mp ht.2⟩
  rw [D.sample,(L.cut D).sample]
  simp only [pack,smul_add,smul_smul,L.a]
  exact Prod.ext rfl (by change D.w-b*κ.a*t'=D.w-κ.a*(b*t');ring)

end Link

end Relative.ScalePath
end PL01.Family

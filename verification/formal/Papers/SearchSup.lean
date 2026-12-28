import Papers.FarChoice
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Search
variable {p ℓ e h k t r a b z d q u v w η : ℝ} {κ κ' : Param} {I : Set ℝ}
  {F : Smooth E} {x y V : E} {N : ℕ} {X : ℕ → E}

open Remote

def costs (p ℓ e : ℝ) (N : ℕ) (I : Set ℝ) (one : Bool) : Set ℝ :=
  {c | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (F : Smooth E) (X : ℕ → E),
    Admissible F p ℓ ∧ 0<F.f (X 0) ∧
    (∀ i<N, Move F e I (X i) (X (i+1)) ∧ (one=true → Single F e I (X i) (X (i+1)))) ∧
    c=F.f (X N)/F.f (X 0)}

lemma mem {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (M : All E p ℓ e q I) (N : ℕ) (one : Bool) : q^N∈costs p ℓ e N I one := by
  obtain ⟨F,X,U,hx,hs,hp⟩ := M
  exact ⟨E,_,_,_,F,X,U,hx,fun i _ => ⟨(hs i).move,fun _ => hs i⟩,
    (eq_div_iff hx.ne').mpr (hp N).symm⟩

theorem search_max (H : Valid p ℓ) (he : 0≤e) (he' : e<1) (B : Best p ℓ e h)
    (hI : Ioi 0 ⊆ I) (one : Bool) (N : ℕ) :
    IsLUB (costs p ℓ e N I one) (factorSq p ℓ h e^N) ∧
    (one=false → factorSq p ℓ h e^N∈costs p ℓ e N I one) := by
  have hh := hI B.1
  have ub : factorSq p ℓ h e^N∈ upperBounds (costs p ℓ e N I one) := by
    rintro _ ⟨E,_,_,_,F,X,U,hx,hs,rfl⟩
    exact (div_le_iff₀ hx).mpr (upper H he hh U (fun i hi => (hs i hi).1))
  by_cases hu : 0≤ℓ ∨ ¬ Interior p ℓ
  · have hm := mem (convex H he he' B hu hh) N one
    exact ⟨⟨ub,fun _ hb => hb hm⟩,fun _ => hm⟩
  push Not at hu
  obtain ⟨D⟩ := wall hu.2 hu.1 he he' B
  refine ⟨⟨ub,?_⟩,?_⟩
  · intro c hc
    have ht : Tendsto (fun q : ℝ => q^N) (𝓝[<] (factorSq p ℓ h e))
        (𝓝 (factorSq p ℓ h e^N)) := tendsto_id.mono_left nhdsWithin_le_nhds |>.pow N
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT D.hQ.1] with q hq
    exact hc (mem (Route.remote D hI hq) N one)
  rintro rfl
  obtain ⟨F,X,U,hx,hs,hp,_⟩ := Route.touches D hI
  exact ⟨Four,_,_,_,F,X,U,hx,fun i _ => ⟨hs i,by simp⟩,(eq_div_iff hx.ne').mpr (hp N).symm⟩

end Relative.Search
end PL01.Family

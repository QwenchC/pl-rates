import Papers.ReadSplice
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Saturated
variable {p ℓ h k α β t e r s u v w η d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {F G : Smooth E} {x y : E}

namespace Lists
variable {l : List ℝ}

open Schedule
variable {a z : Knot E} {V : Set E} {b : E}

def admissibleStep (H : Interior p ℓ) (e h : ℝ) := 0≤h ∧ h≤ steps H e 0

variable (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
include he he'

omit [CompleteSpace E] in
lemma join_one (B : Patch (level (param H)) V b) (A : admissibleStep H e h)
    (hx : a.t ∈ V) (hy : y ∈ V) (hw : 0<a.w)
    (hdot : ⟪a.t,y⟫=cosine (param H) h)
    (hf : Forward V (a.t-cosine (param H) h • y)) :
    advanceTo (param H) (fan V) a h e (factorSq p ℓ h e) y := by
  rcases le_or_gt h 1 with ht|ht
  · rw [cosine,ite_eq_left ht] at hdot
    have hyx : a.t=y := by
      apply sub_eq_zero.mp
      rw [← norm_eq_zero]
      apply (sq_eq_sq₀ (norm_nonneg _) (le_refl (0:ℝ))).mp
      rw [norm_sub_sq_real,hdot,B.unit _ hx,B.unit _ hy];ring
    rw [← hyx]
    exact straight_move H he he' A.1 ht B hx hw
  have h1 := before H he he' A.1 A.2
  obtain ⟨C,hz,hh⟩ := short_spec (param H) (sub_pos.mpr ht) (by linarith only [h1.2])
  conv_lhs at hh => rw [add_sub_cancel]
  rw [hh] at hdot hf
  have hu : 1+(h-1)≤ steps H e 0 := by rw [add_sub_cancel];exact A.2
  have hm := read_arc H he he' hu (sub_pos.mpr ht) B C hz hx hy hw hdot hf
  rwa [add_sub_cancel] at hm

lemma many (B : Patch (level (param H)) V b) (A : ∀ h∈l,admissibleStep H e h)
    (R : Ready V (cosine (param H)) a.t l) (hw : 0<a.w) :
    ∃ (z : Knot E) (K : Set (E × ℝ)), Segment (param H) (fan V) a z K ∧ z.w=0 ∧
      ∀ F : Smooth E, follows (param H) (fan V) a K F →
        ∃ u,walk F.g e a.pt u l ∧ F.f u=prod p ℓ e l*a.value (param H) := by
  induction l generalizing a with
  | nil =>
    obtain ⟨K,hK⟩ := Knot.straight B.sector (B.mem_fan R.mem) hw zero_le_one
    refine ⟨_,K,hK,zero_mul _,?_⟩
    intro F hF
    exact ⟨a.pt,rfl,by rw [prod_nil,one_mul];exact (hF a hK.left (own _)).2⟩
  | cons h t ih =>
    obtain ⟨ha,y,hy,hf,hR⟩ := R
    obtain ⟨u,L,htu,hu,s,hs,heq⟩ := join_one H he he' B (A _ List.mem_cons_self) ha hR.mem hw hy hf
    obtain ⟨z,K,m,hz,hm⟩ := ih (fun v hh => A _ (List.mem_cons_of_mem _ hh)) (a:=u) (htu.symm ▸ hR) hu
    refine ⟨z,L ∪ K,s.join m,hz,?_⟩
    intro F hF
    have ht : follows (param H) (fan V) u K F :=
      fun v hv hfw => hF v (s.right_contact m hv hfw) (go_forward hfw s.forward)
    have hg := (hF a (s.join m).left (own _)).1
    obtain ⟨q,W,T⟩ := hm F ht
    exact ⟨q,⟨u.pt,by rwa [Step,hg],W⟩,by rw [T,heq,prod_cons];ring⟩

end Lists

end Relative.Saturated
end PL01.Family

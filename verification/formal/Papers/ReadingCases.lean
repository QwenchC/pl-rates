import Papers.ReadJoin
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
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {F G : Smooth E} {x y : E}

namespace Lists
variable {l : List ℝ}

lemma short_case (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
    (S : ∀ h∈l,h≠0 → Low H e h) : prod p ℓ e l∈scores.{0} p ℓ e l := by
  have A : ∀ h∈l,admissibleStep H e h := by
    intro h hh
    rcases eq_or_ne h 0 with hz|hz
    · rw [hz]
      exact ⟨le_rfl,(zero_lt_one.trans (site H he he' (le_refl 0)).step).le⟩
    exact ⟨(S h hh hz).1.le,(S h hh hz).2⟩
  let κ := param H
  obtain ⟨V,x,B,_,hv,_⟩ := Schedule.directions (Schedule.level_nn κ) (Schedule.level_lt κ)
    (l:=l) (C:=Schedule.cosine κ)
    (fun h hh => Schedule.cos_range (before H he he' (A h hh).1 (A h hh).2)) le_rfl
  let a : Schedule.Knot (Schedule.Space l.length) := ⟨0,1,x⟩
  obtain ⟨z,K,s,hz,hf⟩ := many H he he' B A (a:=a) hv zero_lt_one
  let T := s.trace B.sector hz
  have ht := Schedule.objective_follows B.sector s hz
  have h0 := (ht a s.left (Schedule.own _)).2
  obtain ⟨u,Y,hu⟩ := hf T.objective ht
  have hx : 0<T.objective.f a.pt := by
    change 0<(s.trace B.sector hz).objective.f a.pt
    rw [h0,Schedule.Knot.value_eq a _ (B.unit _ hv.mem)]
    have : 0<a.w := zero_lt_one
    have := (param H).ha
    positivity
  refine ⟨Schedule.Space l.length,inferInstance,inferInstance,inferInstance,T.objective,a.pt,u,
    ⟨?_,?_,T.objective_nn,⟨_,T.zero_at_end (k:=z.data) s.right.1 hz⟩⟩,hx,Y,?_⟩
  · exact (congrArg (PL T.objective) (param_p H)).mp T.objective_pl
  · exact (congrArg (Strong T.objective) (param_lower H)).mp T.objective_lower
  exact (eq_div_iff hx.ne').mpr ((congrArg (prod p ℓ e l*·) h0).trans hu.symm)

lemma repeated (H : Valid p ℓ) (he : 0≤e)
    (S : ∀ t∈l,t≠0 → h=t) : prod p ℓ e l∈scores.{0} p ℓ e l := by
  obtain ⟨G,V,pl,hl,hn,h0,hx,D⟩ := (sharp (E:=Plane) H he h).2
  suffices R : ∀ i,∃ u,walk G.g e (V i) u l ∧ G.f u=prod p ℓ e l*G.f (V i) by
    obtain ⟨y,W,Y⟩ := R 0
    exact ⟨Plane,inferInstance,inferInstance,inferInstance,G,V 0,y,⟨pl,hl,hn,h0⟩,hx,W,
      (eq_div_iff hx.ne').mpr Y.symm⟩
  induction l with
  | nil => exact fun i => ⟨V i,rfl,by simp⟩
  | cons t l ih =>
    intro i
    have T := ih fun k hk => S k (List.mem_cons_of_mem _ hk)
    rcases eq_or_ne t 0 with ht|ht
    · subst t
      obtain ⟨u,W,hu⟩ := T i
      exact ⟨u,⟨V i,by simp [Step],W⟩,by rw [prod_cons,rest H he,one_mul,hu]⟩
    obtain ⟨u,W,hu⟩ := T (i+1)
    rw [← S _ List.mem_cons_self ht]
    exact ⟨u,⟨_,(D i).1,W⟩,by rw [hu,(D i).2,prod_cons];ring⟩

end Lists

end Relative.Saturated
end PL01.Family

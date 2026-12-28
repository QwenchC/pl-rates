import Papers.ReadingCases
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

lemma high_rate (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
    (S : h≠0 → High H e h) : factorSq p ℓ h e=(1-h*(1+e)*1)^2 := by
  rcases le_or_gt h 0 with hh|hh
  · rw [negative H.valid hh he,amp,abs_of_nonpos hh,abs_of_nonneg (by linarith only [hh] : 0≤1-h)]
    ring
  have ht := (S hh.ne').resolve_left hh.not_gt
  have hs := (stop_spec _ he he').1.trans_le ht
  rw [high_value H hs he (le_of_not_gt fun hu => ht.not_gt ((stop_iff _ he he' hs.le).mpr hu)),
    right]
  ring

lemma high_case (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
    (S : ∀ h∈l,h≠0 → High H e h) : prod p ℓ e l∈scores.{0} p ℓ e l := by
  let G := quad Plane (zero_le_one' ℝ) le_rfl
  have hx : 0<G.f axes.e := by
    change 0<(1:ℝ)/2*‖axes.e‖^2
    rw [axes.en];norm_num
  suffices R : ∀ x : Plane,∃ u,walk G.g e x u l ∧ G.f u=prod p ℓ e l*G.f x by
    obtain ⟨y,W,Y⟩ := R axes.e
    refine ⟨Plane,inferInstance,inferInstance,inferInstance,G,axes.e,y,
      ⟨quad_pl _ _ H.hp'.le,strong_quad _ _ (H.hl'.le.trans H.hp'.le),?_,0,?_⟩,hx,W,
      (eq_div_iff hx.ne').mpr Y.symm⟩
    · intro v
      change 0 ≤ (1:ℝ)/2*‖v‖^2
      positivity
    change (1:ℝ)/2*‖(0:Plane)‖^2=0
    norm_num
  induction l with
  | nil => exact fun x => ⟨x,rfl,by simp⟩
  | cons h l ih =>
    intro x
    obtain ⟨y,W,Y⟩ := ih (fun k hk => S k (List.mem_cons_of_mem _ hk)) (step G (h*(1+e)) x)
    refine ⟨y,⟨_,(step_iff G.g he).mpr ?_,W⟩,?_⟩
    · refine ⟨(1+e) • G.g x,?_,by rw [step,smul_smul]⟩
      rw [add_smul,one_smul,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
    rw [Y,prod_cons,high_rate H he he' (S _ List.mem_cons_self),
      show G.f (step G (h*(1+e)) x)=(1-h*(1+e)*1)^2*G.f x from quad_step _ _ _ _]
    ring

end Lists

end Relative.Saturated
end PL01.Family

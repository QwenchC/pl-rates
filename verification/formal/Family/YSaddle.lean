import Family.YQuad
/-! All lower curvatures and both endpoint classes have the same strict one-line saddle. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w C η z a b d : ℝ} {F G : Smooth E} {x y : E}
open _root_.PL01.Family.Balanced

lemma diagonal_wall (H : Valid p ℓ) (he : 0≤e) (he' : e<1) :
    ∃ (x v : Plane) (η : ℝ),
      Wall (solution H.hp H.hp') p ℓ e (scStep p e)
        ((bench p (scStep p e) e)^2) η x v := by
  let a := √(1-e)
  let b := √(1+e)
  have ha : a^2=1-e := sq_sqrt (sub_nonneg.mpr he'.le)
  have hb : b^2=1+e := sq_sqrt (by positivity)
  have hd := sc_directions H he ha hb
  refine ⟨pt a (b/p),pt ((1+e)*a) ((1-e)*b),?_⟩
  apply make_wall (adm H.hp H.hp' H.hl') _ hd.1 hd.2 _ _ (lower H.hp H.hp' le_rfl)
  · rw [value,ha]
    exact div_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr he')
      (mul_nonneg H.hp.le (sq_nonneg _))) zero_lt_two
  · rw [sc_displacement H he he',value,value]
    ring
  rw [sc_displacement H he he',grad,mul_left_comm p _ (b/p),mul_div_cancel₀ _ H.hp.ne',
    pt,pt,axes_inner axes.en axes.un axes.eu]
  linear_combination -(bench p (scStep p e) e)*(1+e)*ha+(bench p (scStep p e) e)*(1-e)*hb

theorem best_wall (H : Valid p ℓ) (he : 0≤e) (he' : e<1) (B : Best p ℓ e h) :
    ∃ (G : Smooth Plane) (x v : Plane) (η : ℝ),
      Wall G p ℓ e h (factorSq p ℓ h e) η x v := by
  by_cases hi : Interior p ℓ
  · obtain ⟨z,_,A⟩ := (best_iff_aligned hi he he').mp B
    obtain ⟨G,x,v,W⟩ := A.wall he he'
    exact ⟨G,x,v,_,W⟩
  have ht := (unique_best H he he').unique B (edge_best H hi he he')
  rw [strong_all H hi B.1.le he he'.le,ht]
  obtain ⟨x,v,η,W⟩ := diagonal_wall H he he'
  exact ⟨_,x,v,η,W⟩

theorem line_upper (H : Valid p ℓ) (he : 0≤e)
    (hg : Admissible G p ℓ) {V : E} (hr : ‖V-G.g x‖≤e*‖G.g x‖)
    (hy : G.f y≤G.f (x-h • V)) :
    G.f y≤factorSq p ℓ h e*G.f x :=
  hy.trans ((sharp H he h).1 G hg.pl hg.lower hg.nn x _ ((step_iff G.g he).mpr ⟨V,hr,rfl⟩))

theorem line_saddle (H : Valid p ℓ) (he : 0≤e) (he' : e<1) (B : Best p ℓ e h) :
    ∃ (G : Smooth Plane) (x V : Plane), Admissible G p ℓ ∧ 0<G.f x ∧
      ‖V-G.g x‖=e*‖G.g x‖ ∧ 0<‖V‖ ∧
      G.f (x-h • V)=factorSq p ℓ h e*G.f x ∧
      ∀ k : ℝ, k≠h → G.f (x-h • V)<G.f (x-k • V) := by
  obtain ⟨G,x,V,η,W⟩ := best_wall H he he' B
  exact ⟨G,x,V,W.ad,W.start,W.error,W.positive_speed H he he',W.value,
    fun _ ht => W.strict H he he' ht⟩

end Relative
end PL01.Family

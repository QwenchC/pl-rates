import Papers.EscapePrice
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
variable {p ℓ e h t r a b z d q u v w η α : ℝ} {κ κ' : Param} {I : Set ℝ}
  {F G G₁ : Smooth E} {x y y₂ V : E} {N : ℕ} {X : ℕ → E}

open ScalePath Saturated Choice

lemma Single.near (S : Single F e I x y) (hl : F.f y<F.f x) : Closest F e I x y := by
  obtain ⟨V,hv,⟨t,ht,h⟩,hu⟩ := S
  have hn : V≠0 := by
    intro h0
    rw [h,h0,smul_zero,sub_zero] at hl
    exact hl.false
  refine ⟨V,hv,t,ht,h,fun s hs => ⟨?_,?_⟩⟩
  · by_contra! hh
    exact hh.ne (congrArg F.f (hu s hs hh.le))
  intro hh
  have h1 := hu s hs hh
  rw [h] at h1
  have he : s=t := smul_left_injective ℝ hn (sub_right_inj.mp h1)
  exact he.symm ▸ le_rfl

lemma Single.no_tie (S : Single F e I x y) :
    Closest F e I x y ∨ F.f x≤F.f y :=
  (lt_or_ge (F.f y) (F.f x)).imp S.near id

lemma near_move (M : Closest F e I x y) : Move F e I x y := by
  obtain ⟨V,hv,t,ht,h,hs⟩ := M
  exact ⟨V,hv,⟨t,ht,h⟩,fun s hh => (hs s hh).1⟩

variable (H : Interior p ℓ) (O : Orbit (param H) κ' b d (amplitude p ℓ h e) h e)
include O

lemma drops (hx : 0<F.f x) : factorSq p ℓ h e*F.f x<F.f x := by
  rw [← sq_amplitude H.valid O.he]
  exact mul_lt_of_lt_one_left hx (by nlinarith only [O.C.rpos,O.C.rlt])

lemma force_near (U : Admissible F p ℓ) (hx : 0<F.f x)
    (hh : h∈I) (M : Closest F e I x y)
    (hy : F.f y=factorSq p ℓ h e*F.f x) :
    ∃ V, Step F.g h e x y ∧ y=x-h • V ∧ ∀ t∈I,F.f y≤F.f (x-t • V) := by
  obtain ⟨V,hv,t,ht,hy',hs⟩ := M
  have h0 := (hs h hh).1
  have hp := h0.antisymm ((line_upper H.valid O.he U hv le_rfl).trans_eq hy.symm)
  have h1 := (hs h hh).2 hp.ge
  rw [abs_of_pos O.pos] at h1
  have h2 : Step F.g h e x (x-h • V) := (step_iff F.g O.he).mpr ⟨V,hv,rfl⟩
  obtain ⟨G,T⟩ := lift_first H O U hx h2 (hp.symm.trans hy)
  have hl : Strong F (param H).lower := by rw [param_lower];exact U.lower
  have h3 := O.nearest_bound T (lift_turn H O T) hl rfl (hp.symm.trans_lt (hy.trans_lt (drops H O hx)))
    h1 (by rw [← hy',hp])
  subst t
  exact ⟨V,(step_iff F.g O.he).mpr ⟨V,hv,hy'⟩,hy',fun t ht => (hs t ht).1⟩

end Relative.Search
end PL01.Family

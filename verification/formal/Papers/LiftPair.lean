import Papers.SingleOrbit
import Family.PeakForce
import Family.CapMix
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

lemma copy_lift (C : Shift α) (T : Transfer F G α p ℓ h x y) (U : Transfer F G₁ α p ℓ h y y₂) :
    Transfer F G α p ℓ h y y₂ := by
  have hv (w : E) : G.f (up F α w)=G₁.f (up F α w) := (T.val w).trans (U.val w).symm
  refine ⟨T.ad,T.val,T.grad,?_,?_,U.read,?_,?_⟩
  · rw [hv]; exact U.start
  · rw [step,T.grad,← U.grad]
    exact U.land
  · rw [hv,hv]; exact U.hit
  have hg : G.g=G₁.g := by
    funext u
    have he : ∃ w,up F α w=u := by
      by_cases ha : α=0
      · exact ⟨u,by simp [ha,up]⟩
      obtain ⟨J⟩ := Inverse.exists_inv F (lt_of_le_of_ne C.nn (Ne.symm ha)) C.lt
      exact ⟨J.P u,sub_eq_iff_eq_add.mpr (J.eqn u)⟩
    obtain ⟨w,rfl⟩ := he
    rw [T.grad,U.grad]
  rw [hg]
  exact U.diff

variable (H : Interior p ℓ) (O : Orbit (param H) κ' b d (amplitude p ℓ h e) h e)

include O
lemma paid_eq : 1-b=delay p ℓ e h :=
  (eq_div_iff O.C.rpos.ne').mpr O.pay

lemma shifting : Shift (1-b) := ⟨sub_nonneg.mpr O.le,sub_lt_self _ O.L.pos⟩
lemma ratio_eq : adjusted (1-b) h=1+d := by
  rw [adjusted,sub_sub_cancel,div_eq_iff O.L.pos.ne']
  linarith only [O.step]

lemma param_link : κ'=param ((shifting H O).inside H) := by
  have h1 := (shifting H O).scaled_a H
  have h2 := (shifting H O).scaled_m H
  rw [sub_sub_cancel,← O.L.a] at h1
  rw [sub_sub_cancel,← O.L.m] at h2
  exact (show ∀ u v : Param,u.a=v.a → u.m=v.m → u=v from by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ rfl₁ rfl₂
    simp_all only) _ _ h1.symm h2.symm

lemma lift_turn (T : Transfer F G (1-b) p ℓ h x y) :
    Peak κ' O.C.z G (up F (1-b) x) (up F (1-b) y) := by
  have hw := delay_works H O.he O.he' O.short
  rw [← paid_eq H O] at hw
  have hu := (shifting H O).solves H.valid O.he hw
  refine ⟨O.hz,?_,?_,T.ad.nn,T.start,?_,?_⟩
  · rw [param_link H O,param_p]; exact T.ad.pl
  · rw [param_link H O,param_lower]; exact T.ad.lower
  · rw [← O.duration,← ratio_eq H O]; exact T.land
  rw [← O.rate,sq_amplitude H.valid O.he,hu]
  exact T.hit

lemma lift_first (U : Admissible F p ℓ) (hx : 0<F.f x)
    (hs : Step F.g h e x y) (hy : F.f y=factorSq p ℓ h e*F.f x) :
    ∃ G,Transfer F G (1-b) p ℓ h x y := by
  have hw := delay_works H O.he O.he' O.short
  rw [← paid_eq H O] at hw
  exact Saturated.lift H.valid (shifting H O) O.he U hx hw hs hy

end Relative.Search
end PL01.Family

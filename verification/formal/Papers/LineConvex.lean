import Papers.LineDiagonal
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

open ScalePath

lemma via_orbit (H : Interior p ℓ) (he : 0≤e)
    (O : Orbit (param H) κ' b d (amplitude p ℓ h e) h e) (hh : h∈I)
    (hs : ∀ i, ∀ t : ℝ,(O.full axes).f (O.point axes (i+1)+t • O.reading axes i)≤O.val (i+1) →
      O.point axes (i+1)+t • O.reading axes i=O.point axes (i+1)) :
    All Plane p ℓ e (factorSq p ℓ h e) I := by
  have hu := O.ad axes
  rw [param_p,param_lower] at hu
  exact ⟨O.full axes,O.point axes,hu,by rw [(O.hit axes 0).2];exact O.positive 0,
    fun i => single_at O axes hh i (hs i),fun i => by
      rw [(O.hit axes i).2,(O.hit axes 0).2,O.cost i,sq_amplitude H.valid he]⟩

theorem convex (H : Valid p ℓ) (he : 0≤e) (he' : e<1) (B : Best p ℓ e h)
    (hl : 0≤ℓ ∨ ¬Interior p ℓ) (hh : h∈I) :
    All Plane p ℓ e (factorSq p ℓ h e) I := by
  by_cases hi : Interior p ℓ
  · obtain ⟨κ',b,d,⟨O⟩⟩ := ScalePath.optimal hi he he' B
    have hc : 0≤(param hi).lower := by rw [param_lower];exact hl.resolve_right (not_not.mpr hi)
    refine via_orbit hi he O hh (fun i t ht => O.strict_support axes hc _ _ ?_ ?_)
    · rw [add_sub_cancel_left,real_inner_smul_right,O.orth,mul_zero]
    rw [(O.hit axes _).2];exact ht
  exact edge H hi he he' B hh

end Relative.Search
end PL01.Family

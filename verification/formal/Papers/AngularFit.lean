import Papers.AngularShort
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Angular
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {ξ δ c : ℝ}

theorem select (H : Interior p ℓ) (hd : 0<δ) (hg : rad ξ δ 1<1) :
    ∃ h z v, h∈Ioo 1 (stop (param H) (err ξ δ h)) ∧
      Fit H (err ξ δ h) h z v ∧ cos (angle (param H) z v+arctan z)=targetCos ξ δ h := by
  obtain ⟨h,z,S,hs,hf⟩ := reach_turn H hd hg
  have he := (err_pos ξ hd S.step.le).le
  have he' := err_lt hg S.step.le
  have ht := (site H he he' S.base).only he he' S
  have hx : Fit H (err ξ δ h) h z (endAt H (err ξ δ h) z h) := by
    obtain ⟨⟨hx,hy⟩,hb,ht'⟩ := S.spec he he'
    rw [bill,ht',sub_eq_zero] at hb
    exact ⟨⟨S.base,hx,hy⟩,ht',hb.le,.inr hb⟩
  have hu := compare_cos H he he' S.base
  unfold alignedCos terminal at hu
  rw [ht] at hu
  rcases hf with hz|hc
  · subst z
    have A := hu.trans_le hs
    rw [arctan_zero,add_zero] at A
    obtain ⟨k,u,hh,Y,hc⟩ := early_fit H hd hg hx A
    exact ⟨k,0,u,hh,Y,hc⟩
  exact ⟨h,z,_,⟨S.step,(stop_iff _ he he' S.step.le).mpr (S.strict he he')⟩,hx,hu.trans hc⟩

end Relative.Angular
end PL01.Family

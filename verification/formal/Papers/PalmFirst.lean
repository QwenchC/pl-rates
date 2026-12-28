import Papers.PalmMock
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
namespace Haven
variable (f : Haven E q ε ξ ω R)

variable {ν : ℝ}

lemma mock_normal (X : E) : f.normal X (guess f.A X R) (f.mix 1 0) := by
  rw [Frame.mix,one_smul,sub_self,zero_smul,add_zero,guess,clamp,positive]
  rcases le_total (along f.A X) 0 with hl|hl
  · rw [max_eq_right hl,zero_smul,zero_add]
    have hn := f.preceding (ratio_mem f.room.pos _) (f.ortho X) hl
      (fun h => (ratio_norm f.room.pos _).trans (at_cap f.room.pos h))
    rwa [←split_axis] at hn
  rw [max_eq_left hl,←split_axis]
  exact f.radial (ratio_mem f.room.pos X) (by simp [tip])
    (fun h => by rw [add_sub_cancel_left,ratio_norm f.room.pos,at_cap f.room.pos h])

lemma mock_contact (v₀ : Tolerance ξ R ν) (ht : Tiny ν f.A X) (h : Narrow f ν X) :
    f.Site (guess f.A X R) 1 0 ∧ level ε (f.pay (guess f.A X R) 1 0)=g0 ε R f.A X := by
  obtain ⟨hs,hh⟩ := f.tiny_scaled v₀ ht h
  have hx : (clamp f.A X R*max (along f.A X) 0) • f.A+clamp f.A X R • across f.A X=
      clamp f.A X R • positive f.A X := by rw [positive,smul_add,smul_smul]
  have hb := (ratio_norm f.room.pos (positive f.A X)).le.trans (ratio_upper f.room.pos _)
  rw [guess,←hx]
  have hp : 0 < clamp f.A X R := (ratio_mem f.room.pos _).1
  refine ⟨f.at_anchor hs (mul_nonneg hp.le (le_max_right _ _)) hh (hx.symm ▸ hb),?_⟩
  rw [f.anchor_pay,hs.ax,sub_zero,g0,f.axes.aa]

theorem first_exact (run : f.ModelAt δ F) (v₀ : Tolerance ξ R ν) (ht : Tiny ν f.A X) (h : Narrow f ν X) :
    (F.f (δ • X),F.g (δ • X))=mock δ ε R f.A X := by
  obtain ⟨hs,hh⟩ := f.mock_contact v₀ ht h
  obtain ⟨hl,hg⟩ := run.hit hs (f.mock_normal X)
  rw [hl,hg,hh]
  rfl

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family

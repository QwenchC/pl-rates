import Papers.ShieldOff
import Papers.PalmSignal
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

lemma hidden_normal (run : f.ModelAt δ F) (v₀ : Tolerance ξ R ν)
    (h : Narrow f ν (across f.A X)) :
    ∃ J G : E, ⟪J,f.A⟫=0 ∧ ⟪J,X⟫=0 ∧ ⟪J,F.g (δ • X)⟫=0 ∧ ‖G-J‖ ≤ 6*ν ∧
      ∀ Z, ModelAt.price q ε ξ-δ*⟪G,Z⟫ ≤ F.f Z := by
  obtain ⟨r,hr,hv⟩ := f.second run v₀ h
  obtain ⟨u,y,z₀⟩ := f.h.root hr
  obtain ⟨J,h₁,h₂,h₃,he⟩ := erase (f.ortho X) (f.GA r u y) (f.toFrame.normal z₀)
    (f.transverse hr) (f.tiny_T hr h (f.ortho X) v₀.pos.le)
    (f.tiny_G z₀ h v₀.pos.le) v₀.pos.le v₀.small
  exact ⟨J,_,h₁,off_lift h₂ h₁,hv J h₁ h₂ h₃,he,run.guard z₀⟩

include f in
lemma price_le : ModelAt.price q ε ξ ≤ 1 := by
  unfold ModelAt.price Data.cost
  have hm := f.h.m
  have hx := f.h.x
  have hg := f.h.g
  have he := f.law.ep
  have ho := f.law.xp
  exact sub_le_self _ (by positivity)

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family

import Papers.ShieldStrict
import Papers.ShieldBox
import Papers.ShieldSafe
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

lemma chosen {w : Warp} (h : (extra w).Safe) (g : (setup w).Good)
    (u : Container (setup w) (w.η^3)) : ∃ ω, Policy (setup w) (w.η^3) ω := by
  have hh : Hmin (setup w) (w.η^3)=(extra w).H := by
    change w.η*(w.d-w.η*pay w)-100*w.η^3=w.η*(w.d-w.η*(pay w+100*w.η))
    ring
  have hl : startE (setup w) (w.η^3)=(extra w).lo := by
    change level (w.η^3) (-w.x/2-w.m-ell w*w.η^2-20*w.η^3)=
      level (w.η^3) (-w.x/2-w.m-(ell w+20*w.η)*w.η^2)
    unfold level;ring
  obtain ⟨ω,d,τ,ho,hw,hv⟩ := stronger h
  exact ⟨ω,u,g,ho,by rw [hh];exact mul_pos h.η h.h,
    d,τ,by rw [hl,hh];exact hw,hv⟩

theorem policy_exists {η : ℝ} (he : Band p η) :
    ∃ ω, Policy (design η) (η^3) ω :=
  chosen (shield_wave a_pos.le a_sq k₃pos.le k₃cube he.pos he.small)
    (capital he).h (shield_box a_pos.le a_sq k₃pos.le k₃cube he.pos he.small)

end Arc.Shield

end Coin.Trails
end PL01.Family

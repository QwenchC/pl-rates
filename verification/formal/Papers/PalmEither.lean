import Papers.PalmFirst
import Papers.PalmSecond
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

lemma blind_before (run : f.ModelAt δ F) (v₀ : Tolerance ξ R ν)
    (h : Narrow f ν V) (ho : ⟪f.A,V⟫=0) (hl : l ≤ 0) :
    f.blind V 0 (F.g (δ • (l • f.A+V))) := by
  let c := ratio R V
  have hc : c ∈ Ioc (0:ℝ) 1 := ratio_mem f.room.pos _
  have he : ν*(c*‖V‖) ≤ ξ := by
    have hb : c*‖V‖ ≤ R := ratio_upper f.room.pos _
    linarith only [mul_le_mul_of_nonneg_left hb v₀.pos.le,v₀.width,v₀.pos,f.law.xp]
  have hs : f.Small (c • V) := ⟨by rw [real_inner_smul_right,ho,mul_zero],
    h.1.shift hc.1.le he,h.2.1.shift hc.1.le he,h.2.2.shift hc.1.le he⟩
  have hb : ‖c • V‖ ≤ R := (ratio_norm f.room.pos V).le.trans (ratio_upper f.room.pos _)
  have ha : f.Site (f.A+c • V) 1 0 := by
    simpa only [zero_smul,zero_add] using f.at_anchor hs le_rfl
      (by simpa using f.law.xp.le : 0*q.x ≤ ξ) (by simpa only [zero_smul,zero_add] using hb)
  have hn := f.preceding hc ho hl
    (fun h' => (ratio_norm f.room.pos _).trans (at_cap f.room.pos h'))
  have hv : f.normal (l • f.A+V) (f.A+c • V) (f.mix 1 0) := by simpa [Frame.mix] using hn
  rw [(run.hit ha hv).2]
  intro J h₁ h₂ _
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right,h₁,h₂]
  ring

theorem second (run : f.ModelAt δ F) (v₀ : Tolerance ξ R ν)
    (h : Narrow f ν (across f.A X)) :
    ∃ r ∈ Icc (0:ℝ) q.R, f.blind (across f.A X) r (F.g (δ • X)) := by
  have ho := f.ortho X
  rcases le_total (along f.A X) 0 with hl|hl
  · have ht := f.blind_before run v₀ h ho hl
    rw [←split_axis] at ht
    exact ⟨_,left_mem_Icc.mpr f.h.R.le,ht⟩
  have ht := f.blind_second run v₀ h ho hl
  rwa [←split_axis] at ht

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family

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

def blind (X : E) (r : ℝ) (G : E) := ∀ J : E, ⟪J,f.A⟫=0 → ⟪J,X⟫=0 → ⟪J,f.T r⟫=0 → ⟪J,G⟫=0
lemma blind_second (run : f.ModelAt δ F) (v₀ : Tolerance ξ R ν)
    (h : Narrow f ν V) (ho : ⟪f.A,V⟫=0) (hl : 0 ≤ l) :
    ∃ r ∈ Icc (0:ℝ) q.R, f.blind V r (F.g (δ • (l • f.A+V))) := by
  have hr : 0 < R+100 := by linarith only [f.room.pos]
  let t := ratio (R+100) V
  have ht := ratio_mem hr V
  have hs : ∀ c ∈ Icc (0:ℝ) t, f.Small (c • V) := by
    intro c hc
    have he : ν*(c*‖V‖) ≤ ξ := by
      have hy := (mul_le_mul_of_nonneg_right hc.2 (norm_nonneg _)).trans (ratio_upper hr _)
      linarith only [mul_le_mul_of_nonneg_left hy v₀.pos.le,v₀.width,f.law.xp]
    exact ⟨by rw [real_inner_smul_right,ho,mul_zero],h.1.shift hc.1 he,
      h.2.1.shift hc.1 he,h.2.2.shift hc.1 he⟩
  obtain ⟨c,hc,i,r,ha,hb,he⟩ := f.closed_ball l ht hs (fun hu => (at_cap hr hu).ge) ho
  let X := l • f.A+V
  have hu : c ∈ Icc (0:ℝ) 1 := ⟨hc.1.le,hc.2.trans ht.2⟩
  have hv := hs c ⟨hc.1.le,hc.2⟩
  have hm := mix_index hu ha.unit
  have hY : f.Site (f.base X c i r) i r :=
    ⟨ha,hb,f.side_bound hl hc.1.le hv ha,f.energy_bound hl hu hv ha,
      c*l,_,_,hm.1,hm.2,hv,f.base_eq l c i r V⟩
  have hn := f.radial (X:=X) (U:=f.mix i r) ⟨hc.1,hu.2⟩ rfl he
  refine ⟨r,ha.range,?_⟩
  change f.blind V r (F.g (δ • X))
  rw [(run.hit hY hn).2]
  intro J h₁ h₂ h₃
  simp only [base,tip,Frame.mix,X,inner_add_right,inner_sub_right,real_inner_smul_right,h₁,h₂,h₃]
  ring

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family

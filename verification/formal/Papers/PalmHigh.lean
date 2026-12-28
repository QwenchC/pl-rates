import Papers.PalmGuide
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
namespace Haven.Site
variable {f : Haven E q ε ξ ω R} (h : f.Site Y i r)
include h

lemma remote_in (hb : 200/ε ≤ ⟪f.A,Y-f.A⟫) (hu : u ∈ Icc (0:ℝ) 1) :
    ⟪Y-f.A,ε • (Y+(level ε (f.pay Y i r)*(1-u^2)/ε) • f.retreat-Y)⟫ ≤ -(1-u)/ε := by
  rw [add_sub_cancel_left,smul_smul,mul_div_cancel₀ _ f.law.ep.ne',real_inner_smul_right]
  have hr := (h.run_range hu).2
  have hn : 0 ≤ (1-u)/2 := div_nonneg (sub_nonneg.mpr hu.2) (by norm_num)
  have hp := mul_le_mul_of_nonneg_left (f.backwards h hb) (hn.trans hr)
  have hs : -2/ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) f.law.ep.le
  apply le_trans (hp.trans (mul_le_mul_of_nonpos_right hr hs))
  exact le_of_eq (by ring)

lemma remote_path (hb : 200/ε ≤ ⟪f.A,Y-f.A⟫) : f.Legal Y (f.pay Y i r) := by
  let e := level ε (f.pay Y i r)
  have he : 0 ≤ e := (by norm_num : (0:ℝ) ≤ 1/2).trans h.middle.1
  have m : Motion ε 1 e 0 f.retreat (0:E) := flat f.law.ep ⟨he,h.middle.2⟩ f.short (by simp)
  let χ := line ε 1 e Y f.retreat (0:E)
  have hv (u : ℝ) : χ u=Y+(e*(1-u^2)/ε) • f.retreat := by simp only [χ,line,smul_zero,sub_zero]
  refine ⟨χ,⟨he,fun u hu t ht => m.travel u hu t ht Y,?_,?_,?_⟩,?_,line_end zero_lt_one _ _ _⟩
  · intro u hu
    rw [hv]
    have ht := h.large hb hu
    rw [inner_sub_right] at ht
    exact sub_nonneg.mp ((one_div_pos.mpr f.law.ep).le.trans ht)
  · intro u hu x hx
    rw [mem_singleton_iff.mp hx,inner_zero_left]
  · intro u hu U b hm
    rw [hv]
    exact h.remote_cut hb hu (U,b) hm
  intro u hu
  apply cap_bound f.law.ep f.room.pos f.tall hu h.ball (motion_rate m h.middle.2 hu Y)
  intro _
  simpa only [line,smul_zero,sub_zero] using! h.remote_in hb hu

theorem legal : f.Legal Y (f.pay Y i r) := by
  rcases le_total ⟪f.A,Y-f.A⟫ (200/ε) with hb|hb
  · exact h.near_path hb
  exact h.remote_path hb

end Haven.Site

end Arc.Shield

end Coin.Trails
end PL01.Family

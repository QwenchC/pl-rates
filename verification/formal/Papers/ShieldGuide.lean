import Papers.ShieldRemote
import Papers.ShieldLow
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
namespace Arena.Site
variable {f : Arena E q ε ω R} (h : f.Site Y i r)
include h

lemma run_range (hu : u ∈ Icc (0:ℝ) 1) :
    level ε (f.pay Y i r)*(1-u^2)/ε ∈ Icc (0:ℝ) (1/ε) ∧
    (1-u)/2 ≤ level ε (f.pay Y i r)*(1-u^2) := by
  have hv := sub_nonneg.mpr hu.2
  have hp : 1-u ≤ 1-u^2 := by nlinarith only [hu.1,hu.2]
  have hn := hv.trans hp
  refine ⟨⟨div_nonneg (mul_nonneg (by linarith only [h.middle.1]) hn) f.law.ep.le,
    div_le_div_of_nonneg_right ((mul_le_of_le_one_left hn h.middle.2).trans
      (sub_le_self _ (sq_nonneg _))) f.law.ep.le⟩,?_⟩
  linarith only [mul_le_mul h.middle.1 hp hv (by linarith only [h.middle.1])]

lemma large (hb : 200/ε ≤ ⟪f.A,Y-f.A⟫) (hu : u ∈ Icc (0:ℝ) 1) :
    1/ε ≤ ⟪f.A,(Y+(level ε (f.pay Y i r)*(1-u^2)/ε) • f.retreat)-f.A⟫ := by
  rw [add_sub_right_comm,inner_add_right,real_inner_smul_right,f.back]
  have he := f.law.ep
  have ht : 200/ε=200*(1/ε) := by ring
  linarith only [hb,ht,(h.run_range hu).1.2,one_div_pos.mpr he]

lemma carried (hu : u ∈ Icc (0:ℝ) 1) {P : E × ℝ}
    (hc : aff P Y ≤ f.pay Y i r) (hv : 1 ≤ ⟪P.1,f.retreat⟫) :
    1+ε*aff P (Y+(level ε (f.pay Y i r)*(1-u^2)/ε) • f.retreat) ≤
      u^2*level ε (f.pay Y i r) := by
  let e := level ε (f.pay Y i r)*(1-u^2)
  have he : (e/ε)*ε=e := div_mul_cancel₀ _ f.law.ep.ne'
  have hx := mul_le_mul_of_nonneg_left hv (h.run_range hu).1.1
  have hp : 1+ε*f.pay Y i r=level ε (f.pay Y i r) := rfl
  rw [aff,inner_add_right,real_inner_smul_right]
  rw [aff] at hc
  unfold e at he
  linarith only [hp,he,mul_le_mul_of_nonneg_left hc f.law.ep.le,
    mul_le_mul_of_nonneg_left hx f.law.ep.le]

lemma top_origin (hb : 200/ε ≤ ⟪f.A,Y-f.A⟫) (hu : u ∈ Icc (0:ℝ) 1) :
    1+ε*aff (origin f.A) (Y+(level ε (f.pay Y i r)*(1-u^2)/ε) • f.retreat) ≤
      u^2*level ε (f.pay Y i r) := by
  have hv := h.large hb hu
  rw [inner_sub_right,f.axes.aa,div_le_iff₀ f.law.ep] at hv
  rw [f.left_eq]
  linarith only [hv,mul_nonneg f.law.ep.le f.h.x.le,
    mul_nonneg (sq_nonneg u) (show 0 ≤ level ε (f.pay Y i r) by linarith only [h.middle.1])]

lemma remote_cut (hb : 200/ε ≤ ⟪f.A,Y-f.A⟫) (hu : u ∈ Icc (0:ℝ) 1)
    (P : E × ℝ) (hp : P ∈ f.menu) :
    1+ε*aff P (Y+(level ε (f.pay Y i r)*(1-u^2)/ε) • f.retreat) ≤
      u^2*level ε (f.pay Y i r) := by
  rcases hp with rfl|⟨j,hj,s,hs,rfl⟩|⟨s,u',y,hs,rfl⟩
  · exact h.top_origin hb hu
  · have hl := h.top_origin hb hu
    have hr := h.carried hu (h.right _ hs) (f.longT hs)
    rw [plane,combine]
    linarith only [mul_le_mul_of_nonneg_left hl hj.1,
      mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hj.2)]
  exact h.carried hu (h.free hs) (f.longG hs)

end Arena.Site

end Arc.Shield

end Coin.Trails
end PL01.Family

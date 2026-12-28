import Papers.PalmSizes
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

def retreat := triad q.x q.m f.A f.B f.C (-1/4) (21/20) (21/20)
lemma back : ⟪f.A,f.retreat⟫= -1/4 := f.axes.first _ _ _
lemma short : ‖f.retreat‖^2 ≤ 1/2 := by
  rw [retreat,f.axes.norm]
  have hx := f.law.x.1
  have hm := f.law.m.1
  linarith only [div_le_div_of_nonneg_left (sq_nonneg ((-1:ℝ)/4)) (by norm_num) hx,
    div_le_div_of_nonneg_left (sq_nonneg ((21:ℝ)/20)) (by norm_num) hm,
    div_le_div_of_nonneg_left (sq_nonneg ((21:ℝ)/20)) (by norm_num) hx]

lemma longT (hr : r ∈ Icc (0:ℝ) q.R) : 1 ≤ ⟪f.T r,f.retreat⟫ := by
  rw [retreat,f.Ttri,Data.frac]
  have he : q.loss r/q.m ≤ 1/28 := by
    rw [div_le_iff₀ f.h.m,Data.loss]
    linarith only [f.law.wide,hr.2,f.law.r,f.r2 hr,mul_le_of_le_one_left (sq_nonneg r) f.law.α]
  have hh : r/q.m ≤ 1/32 := (div_le_iff₀ f.h.m).mpr
    (by linarith only [hr.2,f.law.r,f.law.wide])
  have hu : 0 ≤ (1/4)*r^2/q.x := by have := f.h.x;positivity
  linarith only [he,hh,hu]
lemma longG (z₀ : q.Root s u y) : 1 ≤ ⟪f.grad s u y,f.retreat⟫ := by
  have he := f.Gv z₀
  rw [Frame.speed,drift,f.Gtri] at he
  rw [retreat,f.Gtri]
  linarith only [he]

lemma backwards (h : f.Site Y i r) (hb : 200/ε ≤ ⟪f.A,Y-f.A⟫) :
    ⟪Y-f.A,f.retreat⟫ ≤ -2/ε := by
  rw [real_inner_comm _ (Y-f.A),retreat,triad,inner_add_left,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left]
  have hx := f.h.x
  have hp := f.law.ep
  have ha : 7/ε ≤ (1/4)/q.x*⟪f.A,Y-f.A⟫ := by
    have ht : (1:ℝ)/28 ≤ (1/4)/q.x := (le_div_iff₀ hx).mpr (by linarith only [f.law.x.2])
    refine le_trans ?_ (mul_le_mul ht hb (by positivity) (by positivity))
    field_simp
    norm_num
  have hh : (21/20)/q.m ≤ 1 := (div_le_iff₀ f.h.m).mpr (by linarith only [f.law.m.1])
  have hv : (21/20)/q.x ≤ 1 := (div_le_iff₀ hx).mpr (by linarith only [f.law.x.1])
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp h.compB).2
    (div_nonneg (by norm_num : (0:ℝ) ≤ 21/20) f.h.m.le)
  have hd := mul_le_mul_of_nonneg_left (abs_le.mp h.compC).2
    (div_nonneg (by norm_num : (0:ℝ) ≤ 21/20) hx.le)
  have hg : 8 ≤ 5/ε := (le_div_iff₀ hp).mpr (by linarith only [f.law.es])
  simp only [neg_div]
  linarith only [ha,hh,hv,hu,hd,hg,show 7/ε=5/ε+2/ε by ring]

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family

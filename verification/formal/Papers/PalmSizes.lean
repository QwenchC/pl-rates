import Papers.PalmHidden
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

lemma heights : level ε (f.pay Y i r) ∈ Icc (firstLevel q ε ξ) 1 := by
  have he := f.law.ep
  refine ⟨?_,add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos he.le h.high)⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (show q.base-20*ξ ≤ f.pay Y i r from by linarith only [h.lower,f.law.xp]) he.le) _

lemma middle : level ε (f.pay Y i r) ∈ Icc (1/2:ℝ) 1 :=
  ⟨f.law.energy.trans h.heights.1,h.heights.2⟩

lemma compB : |⟪f.B,Y-f.A⟫| ≤ 6 := by
  obtain ⟨l,j,z,hj,_,hz,hY⟩ := h.form
  have hu : q.loss r ≤ q.m := by
    have hi := f.h.frac_pos h.range
    rw [Data.frac,sub_pos,div_lt_one f.h.m] at hi
    exact hi.le
  have hv : 0 ≤ q.loss r := add_nonneg h.range.1 (mul_nonneg f.h.ap.le (sq_nonneg _))
  rw [hY,inner_sub_right,inner_add_right,Frame.atY,Frame.mix,
    inner_add_right,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,f.axes.ba,f.dotB]
  have hx := mul_nonneg (sub_nonneg.mpr hj.2) (sub_nonneg.mpr hu)
  have he := mul_le_of_le_one_left (sub_nonneg.mpr hu) (sub_le_self 1 hj.1)
  apply abs_le.mpr
  constructor <;> linarith only [hx,he,hv,(abs_le.mp hz.bx).1,(abs_le.mp hz.bx).2,
    f.law.m.2,f.law.xs]
lemma compC : |⟪f.C,Y-f.A⟫| ≤ 1 := by
  obtain ⟨l,j,z,hj,_,hz,hY⟩ := h.form
  have he : ⟪f.C,f.T r⟫=r^2*(1/4) := (real_inner_comm _ _).trans (f.TC r)
  rw [hY,inner_sub_right,inner_add_right,Frame.atY,Frame.mix,
    inner_add_right,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,f.axes.ca,he]
  have hx := mul_nonneg (sub_nonneg.mpr hj.2) (sq_nonneg r)
  have hv := mul_le_of_le_one_left (sq_nonneg r) (sub_le_self 1 hj.1)
  apply abs_le.mpr
  constructor <;> linarith only [hx,hv,(abs_le.mp hz.cx).1,(abs_le.mp hz.cx).2,
    f.r2 h.range,f.law.xs]
lemma compD : |⟪f.D,Y-f.A⟫| ≤ 1 := by
  obtain ⟨l,j,z,hj,_,hz,hY⟩ := h.form
  rw [hY,inner_sub_right,inner_add_right,Frame.atY,Frame.mix,
    inner_add_right,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,f.da,f.dotD]
  have hx := mul_nonneg (sub_nonneg.mpr hj.2) (mul_nonneg h.range.1 f.h.kp.le)
  have hv := mul_le_of_le_one_left (mul_nonneg h.range.1 f.h.kp.le) (sub_le_self 1 hj.1)
  apply abs_le.mpr
  constructor <;> linarith only [hx,hv,(abs_le.mp hz.dx).1,(abs_le.mp hz.dx).2,
    mul_le_of_le_one_right h.range.1 f.law.κ.2,h.range.2,f.law.r,f.law.xs]

lemma size (hb : ⟪f.A,Y-f.A⟫ ≤ 200/ε) : ‖f.hidden Y‖ ≤ scale ε := by
  let g := scale ε
  have he := f.law.ep
  have hg : 1000 ≤ g := by unfold g scale;rw [le_div_iff₀ he];linarith only [f.law.es]
  have ha : 0 ≤ ⟪f.A,Y-f.A⟫ := by rw [inner_sub_right];exact sub_nonneg.mpr h.side
  have hA : ⟪f.A,Y-f.A⟫^2/q.x ≤ (g/5)^2 := by
    have hu : ⟪f.A,Y-f.A⟫ ≤ g/5 := by rw [show g/5=200/ε by unfold g scale;ring];exact hb
    exact (div_le_self (sq_nonneg _) (by linarith only [f.law.x.1])).trans
      (pow_le_pow_left₀ ha hu 2)
  have hB : ⟪f.B,Y-f.A⟫^2/q.m ≤ 36 := by
    refine (div_le_self (sq_nonneg _) (by linarith only [f.law.m.1])).trans ?_
    nlinarith only [sq_abs ⟪f.B,Y-f.A⟫,pow_le_pow_left₀ (abs_nonneg _) h.compB 2]
  have hC : ⟪f.C,Y-f.A⟫^2/q.x ≤ 1 := by
    refine (div_le_self (sq_nonneg _) (by linarith only [f.law.x.1])).trans ?_
    nlinarith only [sq_abs ⟪f.C,Y-f.A⟫,pow_le_pow_left₀ (abs_nonneg _) h.compC 2]
  have hD : |⟪f.D,Y-f.A⟫/q.κ| ≤ 10 := by
    rw [abs_div,abs_of_pos f.h.kp,div_le_iff₀ f.h.kp]
    linarith only [f.law.κ.1,h.compD]
  rw [hidden]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  apply le_trans (b:=g/2+10)
  · apply add_le_add _ ((mul_le_mul hD f.D1 (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))
    apply le_of_sq_le_sq _ (by linarith only [hg])
    rw [f.axes.norm]
    nlinarith only [hg,hA,hB,hC]
  change g/2+10 ≤ g
  linarith only [hg]

end Haven.Site

end Arc.Shield

end Coin.Trails
end PL01.Family

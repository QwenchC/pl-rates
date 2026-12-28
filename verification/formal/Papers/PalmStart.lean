import Papers.PalmShadow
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

lemma anchor (hz : f.Small z) (hl : 0 ≤ l) (ht : l*q.x ≤ ξ)
    (hr : r ∈ Icc (0:ℝ) q.R) :
    aff (f.top r) (f.A+(l • f.A+z)) ≤ aff (origin f.A) (f.A+(l • f.A+z)) := by
  have he : aff (f.line r) (f.A+(l • f.A+z)) =
      aff (f.line r) f.A-l*(r*(q.x/q.m))-⟪f.T r,z⟫ := by
    simp only [aff,Frame.line,inner_add_right,real_inner_smul_right,f.TA]
    ring
  rw [f.top_aff,he,f.left_eq,inner_add_right,inner_add_right,real_inner_smul_right,
    f.axes.aa,hz.ax]
  linarith only [(abs_le.mp (hz.T hr)).1,f.line_anchor r,ht,f.law.xp,
    mul_nonneg f.law.xp.le (sq_nonneg r),
    mul_nonneg hl (mul_nonneg hr.1 (div_nonneg f.h.x.le f.h.m.le))]

lemma at_anchor (hz : f.Small z) (hl : 0 ≤ l) (ht : l*q.x ≤ ξ)
    (hb : ‖l • f.A+z‖ ≤ R) : f.Site (f.A+(l • f.A+z)) 1 0 := by
  have ha : f.Active (f.A+(l • f.A+z)) 1 0 := by
    refine ⟨right_mem_Icc.mpr zero_le_one,left_mem_Icc.mpr f.h.R.le,?_,?_,
      fun hi => (lt_irrefl _ hi).elim⟩
    · simp [pay,plane,combine]
    intro s hs
    simpa [pay,plane,combine] using f.anchor hz hl ht hs
  refine ⟨ha,by rw [add_sub_cancel_left];exact hb,?_,?_,l,1,z,right_mem_Icc.mpr zero_le_one,
    fun h => h,hz,?_⟩
  · rw [inner_add_right,inner_add_right,real_inner_smul_right,hz.ax,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg hl (f.axes.aa.symm ▸ f.h.x.le))
  · rw [pay,plane,combine,f.left_eq,inner_add_right,inner_add_right,real_inner_smul_right,hz.ax,
      f.axes.aa]
    linarith only [mul_nonneg hl f.h.x.le,f.h.x]
  simp only [Frame.atY,Frame.mix,one_smul,sub_self,zero_smul,add_zero]
  abel

lemma anchor_pay : f.pay (f.A+(l • f.A+z)) 1 0=
    -q.x/2-l*q.x-⟪f.A,z⟫ := by
  rw [pay,plane,combine,f.left_eq,inner_add_right,inner_add_right,real_inner_smul_right,f.axes.aa]
  ring

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family

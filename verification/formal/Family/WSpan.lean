import Family.WCutoff
/-! Recover both branches of the step formula, including zero terminal normal. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
variable {κ : Param} {P : ℝ}

namespace Card

lemma low_span (A : Card κ 0 v P h) (hv : 0<v) (hl : v≤root κ 0) :
    h-1=lowD κ v := by
  by_cases hm : κ.m=0
  · have hx := A.span
    have hp := A.proj
    have ha := κ.ha
    have hu := Mpos v
    rw [lowD_convex hm hv,hx,hp]
    simp only [advance,tangent,ite_eq_left hm,Mzero,arctan_zero,add_zero,
      angle_convex hm,ratio_convex hm,cos_arctan,sin_arctan,show J 0=0 by simp [J],sub_zero]
    change 1+(1-(1/M v)^2)/(2*κ.a*1*1)-J v/(2*κ.a*(v/M v))*(1/M v)-1=_
    rw [J,← Msq v]
    field_simp
    ring
  have hs := low_sin κ hv hl
  have hy := A.coords.2
  rw [Mzero,mul_one,zero_mul,mul_zero,add_zero] at hy
  apply mul_left_cancel₀ hm
  apply add_left_cancel (a:=(1:ℝ))
  rw [lowK_start κ hv,lowK_eq κ hv,eq_div_iff hs.ne',hy,mul_comm v]

lemma full_span (hz : 0≤z) (A : Card κ z (root κ z) (rho κ z) h) :
    h-1=critical κ z := by
  let D := canonical κ hz
  by_cases hm : κ.m=0
  · have hx := (A.convex_coords hm).1
    have hy : -(1-rho κ z^2)/(2*κ.a*M z)+critical κ z*M z=
        -(rho κ z)*cos (arctan (root κ z))+z*rho κ z*sin (arctan (root κ z)) :=
      D.convex₁ hm
    apply mul_right_cancel₀ (Mpos z).ne'
    exact add_left_cancel (hx.trans hy.symm)
  have hx := A.coords.1
  have hy : (1+κ.m*critical κ z)*M z*cos (angle κ z (root κ z))=rho κ z-κ.m*rho κ z :=
    D.coord₁
  exact mul_left_cancel₀ hm (add_left_cancel (mul_right_cancel₀ (Mpos z).ne'
    (mul_right_cancel₀ A.cos_pos.ne' (hx.trans hy.symm))))

lemma step_lt (A : Card κ z v P h) (hp : P≤ratio κ z v)
    (hf : z=0 ∨ P=ratio κ z v) : h-1<1 := by
  have hv := A.before_or_at hp
  rcases hf with hz|hP
  · subst z
    have ha := A.later
    have hb := lowD_mono κ |>.monotoneOn ⟨ha.le,hv.1⟩
      (right_mem_Icc.mpr (ha.le.trans hv.1)) hv.1
    rw [lowD_end] at hb
    rw [low_span A ha hv.1]
    exact hb.trans_lt (critical_lt_one κ le_rfl)
  have hz := A.base
  rw [hP,hv.2 hP] at A
  rw [full_span hz A]
  exact critical_lt_one κ hz

end Card
end Relative
end PL01.Family

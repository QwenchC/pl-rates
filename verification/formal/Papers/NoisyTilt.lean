import Papers.NoisyAngles
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

def base (κ : Param) := 1/(3*(1+2*κ.a))

include O
lemma benchmark : (1-e)/(1+2*κ.a) ≤ r-e := by
  have hh := Ties.quadratic_test O.C O.C.rpos
  have ha := κ.ha
  have ha' := κ'.ha
  rw [div_le_iff₀ (by positivity),O.L.a] at hh
  rw [div_le_iff₀ (by positivity)]
  have hr : b*r≤r-e := by
    linarith only [O.pay,mul_le_mul_of_nonneg_right O.short.le O.he]
  linarith only [hh,mul_le_mul_of_nonneg_left hr ha.le]

lemma min_proj (hm : 0<κ.m) : (1-e)*base κ≤O.σ*O.C.z := by
  have h1 : k κ' d ≤ 3/2 := by
    rw [O.k_eq]
    nlinarith only [O.earlier,κ.hm,hm]
  have hn : 1/2≤κ.n := by unfold Param.n;linarith only [κ.hm]
  have hp := O.benchmark
  have h0 := sub_pos.mpr O.he'
  have ha := κ.ha
  have ht : 0<r-e := lt_of_lt_of_le (by positivity) hp
  have hs := mul_le_mul_of_nonneg_right h1 (mul_pos O.spos O.hz).le
  rw [← mul_assoc,O.stat₃] at hs
  rw [base,show (1-e)*(1/(3*(1+2*κ.a)))=((1-e)/(1+2*κ.a))/3 by field_simp]
  linarith only [hs,mul_le_mul_of_nonneg_right hn ht.le,hp]

lemma tilt_cos :
    cos O.C.turn=(e*(1-O.C.z^2)+2*O.σ*O.C.z)/(1+O.C.z^2) := by
  have hh : O.C.turn=O.C.sumAng-(arctan O.C.z+arctan O.C.z) := by
    unfold Pattern.turn Pattern.sumAng;ring
  rw [hh,cos_sub,O.angle,cos_add,sin_add,cos_arctan,sin_arctan]
  unfold σ
  have ht := sqrt_pos.mpr (by positivity : 0<1+O.C.z^2)
  field_simp
  rw [sq_sqrt (by positivity)]
  ring

lemma turn_test (hm : 0<κ.m) :
    2*base κ/(1+(base κ)^2) ≤ cos O.C.turn := by
  have ha := κ.ha
  have hw : 0<base κ := by unfold base;positivity
  have ht : base κ ≤ 1/3 := by unfold base;gcongr;linarith
  have hz := O.hz
  rcases le_total O.C.z (base κ) with h1|h1
  · have hn : 2*base κ ≤ e*(1-O.C.z^2)+2*O.σ*O.C.z := by
      have hz' : 2*base κ ≤ 1-O.C.z^2 := by nlinarith only [h1,hz,ht]
      linarith only [mul_le_mul_of_nonneg_left hz' O.he,O.min_proj hm]
    rw [O.tilt_cos]
    exact div_le_div₀ (by linarith only [hn,hw]) hn (by positivity) (by gcongr)
  have he : O.C.turn ≤ π/2-(arctan O.C.z+arctan O.C.z) := by
    have hu := O.range.2
    unfold Pattern.sumAng at hu;unfold Pattern.turn
    linarith only [hu]
  have hu := Real.cos_le_cos_of_nonneg_of_le_pi O.C.turn_pos.le
    (by linarith only [pi_pos,arctan_nonneg.mpr O.hz.le] :
      π/2-(arctan O.C.z+arctan O.C.z)≤π) he
  rw [cos_pi_div_two_sub,sin_add,cos_arctan,sin_arctan] at hu
  refine le_trans ?_ hu
  rw [show O.C.z/√(1+O.C.z^2)*(1/√(1+O.C.z^2))+
      1/√(1+O.C.z^2)*(O.C.z/√(1+O.C.z^2))=2*O.C.z/(1+O.C.z^2) by
        rw [div_mul_div_comm,div_mul_div_comm,← sq,sq_sqrt (by positivity)];ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h1)
    (show 0≤1-O.C.z*base κ by nlinarith [O.zlt])]

theorem tilt (hm : 0<κ.m) : (1-κ.a)/2 < cos O.C.turn := by
  have ha := κ.ha
  exact (Ties.trig_bound (z:=base κ) ha le_rfl (by unfold base;rw [div_le_iff₀ (by positivity)];linarith)).trans_le
    (O.turn_test hm)

end Orbit

end Relative.ScalePath
end PL01.Family

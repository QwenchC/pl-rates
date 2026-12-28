import Family.WRead
/-! The projection inequality selects the correct side of the critical root. -/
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
variable (A : Card κ z v P h)
include A

lemma angle_pos : 0 < angle κ z v := by
  have ht := angle_mono κ z A.later
  rw [angle_start] at ht
  exact (arctan_nonneg.mpr A.base).trans_lt ht

lemma cos_pos : 0 < cos (angle κ z v) := Real.cos_pos_of_mem_Ioo
  ⟨by linarith only [pi_pos,A.angle_pos],A.half⟩

lemma gap (hm : κ.m≠0) :
    κ.m*(P-ratio κ z v)*(M z*sin (angle κ z v+arctan z)) =
    ratio κ z v*κ.n*cos (angle κ z v)*(tan (angle κ z v)-target κ z v) := by
  have hp := A.proj
  simp only [tangent,ite_eq_right hm] at hp
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hm (Mpos z).ne') A.sin_pos.ne')] at hp
  rw [mul_sub (ratio κ z v*κ.n*cos _),tan_eq_sin_div_cos]
  rw [mul_assoc (ratio κ z v*κ.n),mul_div_cancel₀ _ A.cos_pos.ne']
  rw [show ratio κ z v*κ.n*cos (angle κ z v)*target κ z v=
    ratio κ z v*cos (angle κ z v)*(v+κ.m*z) by rw [← target_mul κ z v]; ring]
  unfold Param.n
  linear_combination hp - κ.m*ratio κ z v*sin_turn (angle κ z v) z

lemma conv_gap (hm : κ.m=0) :
    (P-ratio κ z v)*sin (angle κ z v+arctan z) = PL01.Family.F κ z v := by
  have hp := A.proj
  have ha := κ.ha
  have ht := A.sin_pos
  simp only [tangent,ite_eq_left hm] at hp
  rw [hp,sub_mul,show (J v-J z)/(2*κ.a*sin (angle κ z v+arctan z))*sin (angle κ z v+arctan z)=(J v-J z)/(2*κ.a) by field_simp,PL01.Family.F,ite_eq_left hm,ratio_convex hm,
    angle_convex hm,sin_add,sin_arctan,cos_arctan,cos_arctan,sin_arctan]
  change _ - M z/M v*(v/M v*(1/M z)+1/M v*(z/M z))=_
  rw [← Msq v]
  have := Mpos z
  have := Mpos v
  field_simp

lemma before_or_at (hp : P ≤ ratio κ z v) :
    v ≤ root κ z ∧ (P=ratio κ z v → v=root κ z) := by
  suffices PL01.Family.F κ z v≤0 ∧ (P=ratio κ z v → PL01.Family.F κ z v=0) from
    ⟨le_of_not_gt fun h0 => this.1.not_gt (F_right κ A.base h0),
     fun h0 => root_unique κ A.base A.later (this.2 h0)⟩
  by_cases hm : κ.m=0
  · rw [← A.conv_gap hm]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) A.sin_pos.le,
      fun h0 => by rw [h0,sub_self,zero_mul]⟩
  have hu := mul_pos (mul_pos (ratio_pos κ z v) κ.npos) A.cos_pos
  have hx := mul_pos (Mpos z) A.sin_pos
  have ht := arctan_tan (show -(π/2)<angle κ z v by linarith only [A.angle_pos,pi_pos]) A.half
  rw [PL01.Family.F,ite_eq_right hm]
  constructor
  · rcases lt_or_gt_of_ne hm with h0|h0
    · have hy := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h0.le (sub_nonpos.mpr hp)) hx.le
      rw [A.gap hm] at hy
      have hh := arctan_strictMono.monotone
        (sub_nonneg.mp (nonneg_of_mul_nonneg_right hy hu))
      rw [ht] at hh
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) h0.le
    have hy := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos h0.le (sub_nonpos.mpr hp)) hx.le
    rw [A.gap hm] at hy
    have hh := arctan_strictMono.monotone
      (sub_nonpos.mp (nonpos_of_mul_nonpos_right hy hu))
    rw [ht] at hh
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) h0.le
  intro h0
  have he := A.gap hm
  rw [h0,sub_self,mul_zero,zero_mul] at he
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hu.ne')
  rw [← hh,ht,sub_self,zero_div]

end Card
end Relative
end PL01.Family

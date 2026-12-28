import Papers.MatchOrder
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Direct
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable (C : Pattern κ d r)
include C

lemma radius_eq : C.ρ=ratio κ C.z C.v := by
  have h := add_pos_of_pos_of_nonneg κ.Apos (mul_nonneg κ.ha.le (sq_nonneg C.v))
  have q := mul_left_cancel₀ h.ne' (C.circle.symm.trans (ratio_circle κ C.z C.v))
  nlinarith only [q,C.ratio,ratio_pos κ C.z C.v]

lemma no_extra : C.z*r=C.z*C.P := by
  linear_combination C.z*C.end₁ + C.flat

lemma cross :
    height κ C.z C.v=C.P*(M C.z*sin (angle κ C.z C.v+arctan C.z)) := by
  rw [sin_turn,height,← radius_eq C]
  split
  · rename_i hm
    rw [angle_convex hm,C.convex₂ hm,no_extra C]
    ring
  rename_i hm
  have h := C.coord₂
  rw [no_extra C] at h
  rw [div_eq_iff hm]
  linear_combination cos (angle κ C.z C.v)*h - sin (angle κ C.z C.v)*C.coord₁

lemma reach :
    1+d=1+advance κ C.z C.v-C.P*cos (angle κ C.z C.v+arctan C.z) := by
  apply mul_left_cancel₀ (Mpos C.z).ne'
  rw [mul_sub,mul_add (M C.z) 1 (advance ..),mul_left_comm (M C.z) C.P,
    cos_turn,advance]
  rw [← radius_eq C]
  have hp := Mpos C.z
  have ha := κ.ha
  split
  · rename_i hm
    have h := C.convex₁ hm
    rw [no_extra C] at h
    rw [angle_convex hm]
    rw [show M C.z*((1-C.ρ^2)/(2*κ.a*M C.z*M C.z)) = (1-C.ρ^2)/(2*κ.a*M C.z)
      by field_simp]
    rw [neg_div] at h
    linarith only [h]
  rename_i hm
  have h := C.coord₂
  rw [no_extra C] at h
  apply mul_right_cancel₀ hm
  rw [show M C.z*((C.ρ*(cos (angle κ C.z C.v)+C.v*sin (angle κ C.z C.v))/M C.z-1)/κ.m) =
      (C.ρ*(cos (angle κ C.z C.v)+C.v*sin (angle κ C.z C.v))-M C.z)/κ.m by field_simp]
  rw [sub_mul,add_mul,div_mul_cancel₀ _ hm]
  linear_combination cos (angle κ C.z C.v)*C.coord₁ + sin (angle κ C.z C.v)*h -
    (1+κ.m*d)*M C.z*sin_sq_add_cos_sq (angle κ C.z C.v)

theorem as_card (hd : 0<d) : Card κ C.z C.v C.P (1+d) := by
  refine ⟨C.base,C.later,C.angle',C.tangent,?_,reach C,lt_add_of_pos_right _ hd⟩
  have ht := angle_mono κ C.z C.later
  rw [angle_start] at ht
  have S := Real.sin_pos_of_pos_of_lt_pi
    (show 0<angle κ C.z C.v+arctan C.z by linarith only [ht,arctan_nonneg.mpr C.base])
    (by linarith only [C.angle',arctan_lt_pi_div_two C.z])
  rw [tangent_eq,cross C,mul_div_cancel_right₀ _ (mul_pos (Mpos _) S).ne']

omit C in
lemma endpoint (κ : Param) (hz : 0≤z) :
    Card κ z (root κ z) (rho κ z) (1+critical κ z) :=
  as_card (canonical κ hz) (critical_pos κ hz)

end Relative.Direct
end PL01.Family

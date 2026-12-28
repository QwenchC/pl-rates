import Papers.LocalAngles
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns.Rates
variable {κ : Param} {a b c d e t z w x y r p l v K : ℝ}

namespace Separated
variable (H : Separated κ)
include H

lemma critical_value (hz : 0≤z) (hd : IsAlgebraic ℚ (critical κ z)) :
    Transcendental ℚ (rho κ z^2) := by
  intro hr
  have hu := rho_pos κ z
  have ht := rho_lt κ hz
  have hc := H.bnum.mul (isAlgebraic_one.sub hr)
  have hne : κ.b*(1-rho κ z^2)≠0 :=
    mul_ne_zero κ.bpos.ne' (by nlinarith)
  suffices IsAlgebraic ℚ z ∧ IsAlgebraic ℚ (root κ z) from H.exclude hz this.1 this.2
  by_cases hm : κ.m=0
  · have hb := (hd.add isAlgebraic_one).sub (alg_div ((alg_div isAlgebraic_one hr).sub
      isAlgebraic_one) (alg_two.mul H.a))
    exact paired hr hc hne (ratio_pair κ z) hd hb (flat_pair hm z)
  have hk : IsAlgebraic ℚ (critK κ z^2) := by
    rw [← critical_eq]
    exact (isAlgebraic_one.add (H.m.mul hd)).pow 2
  have hg := (alg_two.mul hr).mul H.m
  have ha := alg_div ((hk.mul hr).sub (hr.mul (isAlgebraic_one.add ((H.m.pow 2).mul hr)))) hg
  have hb := alg_div ((hk.mul (isAlgebraic_one.sub hc)).sub
    (hr.mul ((H.nnum.pow 2).sub ((H.m.pow 2).mul hc)))) hg
  exact paired hr hc hne (ratio_pair κ z) ha hb (mixed_pair hm z)

lemma flat_low (hm : κ.m=0) (hv : 0<v) (hd : IsAlgebraic ℚ (lowD κ v))
    (hr : IsAlgebraic ℚ (lowR κ v)) : False := by
  have h₁ := isAlgebraic_one.sub ((alg_two.mul H.a).mul hd)
  have h₂ := ((alg_two.mul (isAlgebraic_one.add H.a)).mul hr).neg
  have hM : IsAlgebraic ℚ (M v) :=
    quadratic _ _ 1 h₁ h₂ isAlgebraic_one (flat_low_eq hm hv) (.inr (.inr one_ne_zero))
  have h : IsAlgebraic ℚ v := IsAlgebraic.of_pow (n:=2) (by decide) (by
    simpa only [Msq,add_sub_cancel_left] using (hM.pow 2).sub isAlgebraic_one)
  have he : arctan v=v*(1-2*κ.a*lowD κ v) := by
    have ha := κ.ha
    rw [lowD_convex hm hv];field_simp;ring
  exact (H.sep _ ⟨arctan_pos.mpr hv,arctan_lt_pi_div_two _⟩ (as_angle h)).1 hm
    (by rw [he];exact h.mul h₁)

lemma mixed_low (hm : κ.m≠0) (hv : v∈Ioc 0 (root κ 0))
    (hd : IsAlgebraic ℚ (lowD κ v)) (hr : IsAlgebraic ℚ (lowR κ v)) : False := by
  have hk : IsAlgebraic ℚ (lowK κ v) := by
    rw [← lowK_start κ hv.1];exact isAlgebraic_one.add (H.m.mul hd)
  have hb : κ.b^2-κ.b≠0 := by
    intro e
    have hq : κ.b*(κ.b-1)=0 := by linarith
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left κ.bpos.ne')
    have ht := κ.brel
    rw [he] at ht;exact hm (by linarith)
  have hq := (alg_div H.m H.pnum).mul hr
  have hρ : IsAlgebraic ℚ (ratio κ 0 v) :=
    quadratic _ _ _ ((H.bnum.pow 2).sub H.bnum) ((alg_two.mul H.bnum).mul hq).neg
      ((H.bnum.add (hq.pow 2)).sub (hk.pow 2)) (short_quad hv) (.inl hb)
  have hw : IsAlgebraic ℚ (ratio κ 0 v*v) :=
    IsAlgebraic.of_pow (n:=2) (by decide) (by
      rw [short_sq];exact H.bnum.mul (isAlgebraic_one.sub (hρ.pow 2)))
  have h := exchange (ratio_pos κ 0 v).ne' rfl hρ hw
  have hk' : 0 < lowK κ v := by
    rw [lowK_eq κ hv.1]
    exact div_pos (mul_pos (ratio_pos κ _ _) hv.1) (low_sin κ hv.1 hv.2)
  have hs := exchange hk'.ne' (short_sin hv) hk hw
  have he : angle κ 0 v=κ.K*arctan (v/κ.K) := by simp [angle]
  rw [he] at hs
  exact (H.sep _ ⟨arctan_pos.mpr (div_pos hv.1 κ.Kpos),arctan_lt_pi_div_two _⟩
    (as_angle (alg_div h H.knum))).2 hm (AngleNumber.of_sin hs)

lemma low_value (hv : v∈Ioc 0 (root κ 0)) (hd : IsAlgebraic ℚ (lowD κ v)) :
    Transcendental ℚ (lowR κ v^2) := by
  intro e
  have h := IsAlgebraic.of_pow (by decide) e
  by_cases hm : κ.m=0
  · exact H.flat_low hm hv.1 hd h
  exact H.mixed_low hm hv hd h

lemma star_exclusion : Transcendental ℚ (starZ κ^2) := by
  intro h
  have hz := IsAlgebraic.of_pow (by decide) h
  exact H.exclude (star_spec κ).1.le hz (by
    rw [← star_root,starV];exact (alg_div H.nnum hz).sub (H.m.mul hz))

lemma optimal_value : Transcendental ℚ (rho κ (starZ κ)^2) := by
  intro h
  have he := value_star κ
  unfold denStar at he
  apply H.star_exclusion
  exact quadratic _ _ _ ((h.mul (H.m.pow 2)).sub isAlgebraic_one)
    ((h.mul (H.bnum.sub ((alg_two.mul H.m).mul H.nnum))).sub H.bnum)
    (h.mul (H.nnum.pow 2)) (by linarith) (.inr (.inr
      (mul_ne_zero (sq_pos_of_pos (rho_pos κ _)).ne' (sq_pos_of_pos κ.npos).ne')))

lemma optimal_step : Transcendental ℚ (starStep κ) := by
  intro h
  apply H.star_exclusion
  by_cases hm : κ.m=0
  · have hh := ((h.sub isAlgebraic_one).mul (alg_two.mul H.a))
    have hw : 0<starStep κ-1 := sub_pos.mpr (starStep_mem κ).1
    refine linear _ _ (hh.add isAlgebraic_one) (hh.sub isAlgebraic_one) ?_ (.inl ?_)
    · have hp := κ.ha
      rw [convex_optimal_step hm]
      field_simp;ring
    have hp := κ.ha
    positivity
  have hi : IsAlgebraic ℚ (critK κ (starZ κ)^2) := by
    rw [← critical_eq]
    have he := h.sub isAlgebraic_one
    rw [starStep,add_sub_cancel_left] at he
    exact (isAlgebraic_one.add (H.m.mul he)).pow 2
  have he := step_star κ
  unfold denStar at he
  refine quadratic _ _ _ (hi.mul (H.m.pow 2))
    ((hi.mul (H.bnum.sub ((alg_two.mul H.m).mul H.nnum))).sub (H.nnum.pow 2))
    ((hi.mul (H.nnum.pow 2)).sub ((H.nnum.pow 2).mul H.bnum)) (by linarith) ?_
  exact .inl (mul_ne_zero (sq_pos_of_pos (critK_pos κ _)).ne' (pow_ne_zero _ hm))

end Separated
end PL01.Family.RealSigns.Rates

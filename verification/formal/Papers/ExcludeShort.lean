import Papers.ExcludeCritical
import Papers.ShortEliminate
/-! At an algebraic step the simultaneous algebraicity of the short ordinate is impossible. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns.Rates
variable {κ : Param} {a b c d e t z w x y r p l v K : ℝ}

namespace Deep
variable (H : Deep κ)
include H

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
  exact (as_angle h).no_flat H.hl (arctan_pos.mpr hv) (by rw [he];exact h.mul h₁)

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
  exact (as_angle (alg_div h H.knum)).no_turn H.gs
    ⟨arctan_pos.mpr (div_pos hv.1 κ.Kpos),arctan_lt_pi_div_two _⟩ H.knum
    (H.irrational hm) (AngleNumber.of_sin hs)

lemma low_value (hv : v∈Ioc 0 (root κ 0)) (hd : IsAlgebraic ℚ (lowD κ v)) :
    Transcendental ℚ (lowR κ v^2) := by
  intro e
  have h := IsAlgebraic.of_pow (by decide) e
  by_cases hm : κ.m=0
  · exact H.flat_low hm hv.1 hd h
  exact H.mixed_low hm hv hd h

end Deep

end PL01.Family.RealSigns.Rates

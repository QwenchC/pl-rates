import Papers.TwoAxes
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Sphere
variable {x y a b : E} {d n k m : ℕ} {e t u z : ℝ}


lemma window (he : 0≤e) (he' : e≤1) (ht : 0≤t) (ht' : t≤1) :
    (∫ z,signPrice e t z ∂coords 0)=
      ((∫ s in (0:ℝ)..π,sin s^2)-(∫ s in alpha e t..omega e t,sin s^2))/π := by
  have h : area 0=π := by simp [area]
  obtain ⟨ha,hw,hp⟩ := angles_le he ht ht'
  let J := Ioo (alpha e t) (omega e t)
  have hs : J ⊆ Ioc (0:ℝ) π := fun _ hz => ⟨ha.trans_lt hz.1,hz.2.le.trans hp⟩
  rw [coord_integral 0 (sign_meas _ _),h]
  simp only [pow_zero,one_mul]
  congr 1
  rw [intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_of_le hw]
  have hi : IntegrableOn (fun z => sin z^2) (Ioc 0 π) volume :=
    (continuous_sin.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hz : (∫ z in Ioc (0:ℝ) π,J.indicator (fun z => sin z^2) z)=
      ∫ z in Ioc (alpha e t) (omega e t),sin z^2 := by
    rw [setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right hs]
    exact setIntegral_congr_set Ioo_ae_eq_Ioc
  rw [← hz,← integral_sub hi (hi.indicator measurableSet_Ioo)]
  apply setIntegral_congr_fun measurableSet_Ioc
  exact fun z h => sign_angle he he' ht ht' (Ioc_subset_Icc_self h)

lemma planar_formula (he : 0≤e) (he' : e≤1) (ht : 0≤t) (ht' : t≤1) :
    (∫ z,signPrice e t z ∂coords 0)=
      (arcsin e-e*√(1-e^2)*cos (2*arcsin (e*t)))/π := by
  rw [window he he' ht ht',integral_sin_sq,integral_sin_sq,sin_zero,sin_pi]
  have hs (x : ℝ) : sin x*cos x=sin (2*x)/2 := by rw [sin_two_mul];ring
  rw [hs (alpha e t),hs (omega e t),alpha,omega,
    show 2*(π-arcsin e+arcsin (e*t))=2*π-(2*arcsin e-2*arcsin (e*t)) by ring,
    sin_two_pi_sub,mul_add,sin_add,sin_sub,sin_two_mul (arcsin e),
    sin_arcsin (by linarith only [he]) he',cos_arcsin]
  ring

def Ltwo (e : ℝ) := (arcsin e-e*√(1-e^2))/π

theorem planar_at_zero (he : 0≤e) (he' : e≤1) :
    (∫ z,signPrice e 0 z ∂coords 0)=Ltwo e := by
  rw [planar_formula he he' le_rfl zero_le_one]
  simp [Ltwo]

theorem planar_lower (he : 0≤e) (he' : e≤1) (ht : 0≤t) :
    Ltwo e ≤ ∫ z,signPrice e t z ∂coords 0 := by
  have h (t : ℝ) (h₁ : 0≤t) (h₂ : t≤1) : Ltwo e ≤ ∫ z,signPrice e t z ∂coords 0 := by
    rw [planar_formula he he' h₁ h₂,Ltwo]
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (mul_le_of_le_one_right (by positivity) (cos_le_one _)) _) pi_pos.le
  rcases le_total t 1 with ht'|ht'
  · exact h _ ht ht'
  apply (h 1 zero_le_one le_rfl).trans
  apply integral_mono_ae (sign_int _ _) (sign_int _ _)
  filter_upwards [coords_support 0] with z hz
  have hu : e^2*(1+1^2+2*1*z) ≤ e^2*(1+t^2+2*t*z) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0≤1+z by linarith [hz.1])]
  unfold signPrice
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact False.elim (h₂ (h₁.trans hu))
  · nlinarith [hz.1,hz.2]
  exact le_rfl

end Sphere

end PL01.Family.Relative.OneQuery.Haar

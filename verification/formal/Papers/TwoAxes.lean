import Papers.CostLaw
/-! Paper V, dimension two. The correct decision uses a sign and a length. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Sphere
variable {x y a b : E} {d n k m : ℕ} {e t u z : ℝ}


def signPrice (e t z : ℝ) := if 1-z^2≤e^2*(1+t^2+2*t*z) then 1-z^2 else 0

lemma sign_meas (e t : ℝ) : Measurable (signPrice e t) := by
  unfold signPrice
  apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

lemma sign_int (e t : ℝ) : Integrable (signPrice e t) (coords 0) := by
  have h := integrable_axis (coords_support 0) (show Continuous (fun z : ℝ => 1-z^2) by fun_prop)
  have hs : MeasurableSet {z : ℝ | 1-z^2 ≤ e^2*(1+t^2+2*t*z)} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  exact h.indicator hs

def alpha (e t : ℝ) := arcsin e+arcsin (e*t)
def omega (e t : ℝ) := π-arcsin e+arcsin (e*t)

lemma angles_le (he : 0 ≤ e) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ alpha e t ∧ alpha e t ≤ omega e t ∧ omega e t ≤ π := by
  have h0 : e*t ≤ e := mul_le_of_le_one_right he ht'
  unfold alpha omega
  exact ⟨add_nonneg (arcsin_nonneg.mpr he) (arcsin_nonneg.mpr (mul_nonneg he ht)),
    by linarith only [arcsin_le_pi_div_two e],by linarith only [arcsin_le_arcsin h0]⟩

lemma price_factor (he : 0≤e) (he' : e≤1) (ht : 0≤t) (ht' : t≤1) (z : ℝ) :
    1-z^2-e^2*(1+t^2+2*t*z)=(cos (alpha e t)-z)*(z-cos (omega e t)) := by
  have h' : e*t ≤ 1 := (mul_le_of_le_one_right he ht').trans he'
  have h0 := mul_nonneg he ht
  have ha := sq_sqrt (show 0 ≤ 1-e^2 by nlinarith)
  have hb := sq_sqrt (show 0 ≤ 1-(e*t)^2 by nlinarith)
  rw [alpha,omega,cos_add,cos_add,cos_pi_sub,sin_pi_sub,cos_arcsin,cos_arcsin,
    sin_arcsin (by linarith only [he]) he',sin_arcsin (by linarith only [h0]) h']
  linear_combination - (√(1-(e*t)^2))^2*ha-(1-e^2)*hb

lemma sign_angle (he : 0≤e) (he' : e≤1) (ht : 0≤t) (ht' : t≤1)
    (hz : z ∈ Icc 0 π) :
    signPrice e t (cos z)=sin z^2-(Ioo (alpha e t) (omega e t)).indicator (fun t => sin t^2) z := by
  obtain ⟨ha,hw,hp⟩ := angles_le he ht ht'
  have hu : alpha e t ∈ Icc 0 π := ⟨ha,hw.trans hp⟩
  have hv : omega e t ∈ Icc 0 π := ⟨ha.trans hw,hp⟩
  have hr : e^2*(1+t^2+2*t*cos z)<1-cos z^2 ↔ z ∈ Ioo (alpha e t) (omega e t) := by
    rw [← sub_pos,price_factor he he' ht ht',mul_pos_iff,mem_Ioo,
      ← strictAntiOn_cos.lt_iff_gt hz hu,← strictAntiOn_cos.lt_iff_gt hv hz]
    have hh := strictAntiOn_cos.antitoneOn hu hv hw
    constructor
    · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
      · exact ⟨sub_pos.mp h₁,sub_pos.mp h₂⟩
      linarith only [hh,h₁,h₂]
    exact fun k => Or.inl ⟨sub_pos.mpr k.1,sub_pos.mpr k.2⟩
  by_cases hx : z ∈ Ioo (alpha e t) (omega e t)
  · rw [indicator_of_mem hx,sub_self,signPrice,ite_eq_right (hr.mpr hx).not_ge]
  rw [indicator_of_notMem hx,sub_zero,signPrice,ite_eq_left (not_lt.mp (mt hr.mp hx)),sin_sq]

end Sphere

end PL01.Family.Relative.OneQuery.Haar

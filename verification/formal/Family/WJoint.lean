import Family.WSide
/-! Joint convexity with an explicit remainder in both displacement coordinates. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
def bend (C a b : ℝ) := a^2+b^2-2*C*a*b

lemma bend_lb (hC : C ∈ Icc (-1) 1) (a b : ℝ) :
    (|a|-|b|)^2 ≤ bend C a b := by
  have hc : |C| ≤ 1 := abs_le.mpr hC
  have hu := (le_abs_self (C*a*b)).trans (by
    rw [abs_mul,abs_mul];exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg a) hc) (abs_nonneg b) : |C*a*b| ≤ |a| * |b|)
  unfold bend
  linarith only [hu,sq_abs a,sq_abs b]

lemma average (p r C η h k u v a b : ℝ) (hs : a+b=1) :
    a*minor p r C η (h-(a*h+b*k)) (u-(a*u+b*v))+
    b*minor p r C η (k-(a*h+b*k)) (v-(a*u+b*v)) =
    r^2+p*η*(a*b)*bend C (h-k) (u-v) := by
  rw [show b=1-a by linarith only [hs]]
  unfold minor bend
  ring

/-- Convexity in actual step and absolute displacement radius. The barycenter is
    written as a relative error as well, so either zero stepsize is allowed. -/
theorem joint (H : Valid p ℓ) (hh : 0≤h) (hk : 0≤k)
    (he : 0≤e) (ht : 0≤t) (ha : 0≤a) (hb : 0≤b) (hs : a+b=1) (hu : 0≤u)
    (hw : (a*h+b*k)*u=a*(h*e)+b*(k*t)) :
    factorSq p ℓ (a*h+b*k) u+p^2*(a*b)*(|h-k|-|h*e-k*t|)^2 ≤
    a*factorSq p ℓ h e+b*factorSq p ℓ k t := by
  obtain ⟨r,C,η,hr,J⟩ := all_floor H (add_nonneg (mul_nonneg ha hh) (mul_nonneg hb hk)) hu
  have hx := add_le_add (mul_le_mul_of_nonneg_left (J.lower h e hh he) ha)
    (mul_le_mul_of_nonneg_left (J.lower k t hk ht) hb)
  rw [hr]
  rw [hw,average _ _ _ _ _ _ _ _ _ _ hs] at hx
  apply le_trans _ hx
  apply add_le_add le_rfl
  have hy : p^2 ≤ p*η := by rw [sq]; exact mul_le_mul_of_nonneg_left J.eta.1 H.hp.le
  have hz := mul_nonneg ha hb
  exact mul_le_mul (mul_le_mul_of_nonneg_right hy hz) (bend_lb J.co _ _)
    (sq_nonneg _) (mul_nonneg ((sq_nonneg p).trans hy) hz)

theorem fixed_error (H : Valid p ℓ) (hh : 0≤h) (hk : 0≤k) (he : 0≤e)
    (ha : 0≤a) (hb : 0≤b) (hs : a+b=1) :
    factorSq p ℓ (a*h+b*k) e+p^2*(a*b)*(1-e)^2*(h-k)^2 ≤
    a*factorSq p ℓ h e+b*factorSq p ℓ k e := by
  have hv := joint H hh hk he he ha hb hs he (by ring)
  have hy : (|h-k|-|h*e-k*e|)^2=(1-e)^2*(h-k)^2 := by
    rw [← sub_mul,abs_mul,abs_of_nonneg he,show |h-k|-|h-k| * e=(1-e)* |h-k| by ring,mul_pow,sq_abs]
  rwa [hy,← mul_assoc (p^2*(a*b))] at hv

end Relative
end PL01.Family

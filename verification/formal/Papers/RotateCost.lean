import Papers.CoordinateLaw
/-! For d ≥ 3 the marginal density decreases with squared distance from zero.
Reflect across the midpoint of a translated pair of caps. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Sphere
variable {x y a b : E} {d n k m : ℕ} {e t u z : ℝ}


def density (k : ℕ) (z : ℝ) := √(1-z^2) ^ k

lemma density_cont (k : ℕ) : Continuous (density k) := by unfold density;fun_prop

lemma polar (k : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ z, f z ∂coords (k+1)) = (∫ z in (-1:ℝ)..1, density k z*f z)/area (k+1) := by
  rw [coord_integral _ hf.measurable]
  congr 1
  have h := intervalIntegral.integral_comp_mul_deriv
    (a:=0) (b:=π) (f':=fun t => -sin t) (fun t _ => hasDerivAt_cos t)
    continuous_sin.neg.continuousOn (g:=fun z => density k z*f z) ((density_cont k).mul hf)
  rw [cos_zero,cos_pi,intervalIntegral.integral_symm (b:=1)] at h
  rw [← neg_inj,← h,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le pi_pos.le] at ht
  dsimp only [Function.comp_apply,density]
  rw [← Real.sin_eq_sqrt_one_sub_cos_sq ht.1 ht.2,pow_succ]
  ring

def price (e t z : ℝ) := min (1-z^2) (e^2*(1+t^2+2*t*z))
def cap (e z : ℝ) := max 0 (1-e^2-z^2)
def shift (k : ℕ) (e t z : ℝ) := density k z*(price e t z-price e 0 z)
lemma price_cont (e t : ℝ) : Continuous (price e t) := by unfold price;fun_prop
lemma shift_cont (k : ℕ) (e t : ℝ) : Continuous (shift k e t) :=
  (density_cont k).mul ((price_cont _ _).sub (price_cont _ _))

lemma shift_point (k : ℕ) (he : 0≤e) (he' : e≤1) (t z : ℝ) :
    density k z*(cap e z-cap e (z+e^2*t)) ≤ shift k e t z := by
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sqrt_nonneg _) _)
  have h : price e 0 z=1-z^2-cap e z := by
    simp only [price,cap,zero_pow (by decide : 2≠0),zero_mul,mul_zero,add_zero,mul_one]
    rcases le_total (1-z^2) (e^2) with h|h
    · rw [min_eq_left h,max_eq_left (by linarith),sub_zero]
    rw [min_eq_right h,max_eq_right (by linarith)]
    ring
  rw [h,price,le_sub_iff_add_le,le_min_iff]
  have ha : 0≤(1-e^2)*e^2*t^2 :=
    mul_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) (sq_nonneg _)
  unfold cap
  constructor
  · linarith only [le_max_left 0 (1-e^2-(z+e^2*t)^2)]
  linarith only [ha,le_max_right 0 (1-e^2-(z+e^2*t)^2)]

lemma cap_mono (e : ℝ) (h : z^2≤u^2) (k : ℕ) :
    0 ≤ (density k z-density k u)*(cap e z-cap e u) :=
  mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (sqrt_nonneg _)
    (Real.sqrt_le_sqrt (by linarith)) _)) (sub_nonneg.mpr (max_le_max le_rfl (by linarith)))

lemma cap_pair (k : ℕ) (he : 0≤e) (he' : e≤1) (t z : ℝ) :
    0 ≤ shift k e t z+shift k e t (-e^2*t-z) := by
  let y := -e^2*t-z
  have h1 := shift_point k he he' t z
  have h2 := shift_point k he he' t y
  rw [show y+e^2*t= -z by unfold y;ring,show cap e (-z)=cap e z by simp [cap]] at h2
  rw [show z+e^2*t= -y by unfold y;ring,show cap e (-y)=cap e y by simp [cap]] at h1
  change 0 ≤ shift k e t z+shift k e t y
  rcases le_total (z^2) (y^2) with h|h
  · linarith only [h1,h2,cap_mono e h k]
  linarith only [h1,h2,cap_mono e h k]

end Sphere

end PL01.Family.Relative.OneQuery.Haar

import Papers.RotateCost
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Sphere
variable {x y a b : E} {d n k m : ℕ} {e t u z : ℝ}


lemma shift_nonneg (k : ℕ) (he : 0≤e) (he' : e≤1) (ht : 0≤t) :
    0 ≤ ∫ z in (-1:ℝ)..1,shift k e t z := by
  let f := shift k e t
  let c := e^2*t
  have hc : 0≤c := by unfold c;positivity
  have hf : Continuous f := shift_cont k e t
  have hi (a b : ℝ) := hf.intervalIntegrable a b (μ:=volume)
  have h0 (z : ℝ) (hz : 1-c≤z) : 0≤f z := by
    apply le_trans _ (shift_point k he he' t z)
    have hu : cap e (z+c)=0 :=
      max_eq_left (by nlinarith only [hz,sq_nonneg e,sq_nonneg (z+c-1)])
    change 0 ≤ density k z*(cap e z-cap e (z+c))
    rw [hu,sub_zero]
    exact mul_nonneg (pow_nonneg (sqrt_nonneg _) _) (le_max_left _ _)
  by_cases hb : 1-c ≤ -1
  · exact intervalIntegral.integral_nonneg (by norm_num) (fun z hz => h0 z (hb.trans hz.1))
  change 0 ≤ ∫ z in (-1:ℝ)..1,f z
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (1-c)) (hi _ _)]
  have h1 := intervalIntegral.integral_nonneg (μ:=volume) (f:=fun z => f z+f (-c-z))
    (le_of_not_ge hb) (fun z _ => by simpa only [c,neg_mul] using cap_pair k he he' t z)
  rw [intervalIntegral.integral_add (hi _ _)
    ((by fun_prop : Continuous (fun z => f (-c-z))).intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left,show -c-(1-c)=-1 by ring,show -c- -1=1-c by ring] at h1
  exact add_nonneg (by linarith only [h1])
    (intervalIntegral.integral_nonneg (by linarith only [hc]) (fun z hz => h0 z hz.1))

theorem off_center (k : ℕ) (he : 0≤e) (he' : e≤1) (ht : 0≤t) :
    (∫ z, price e 0 z ∂coords (k+1)) ≤ ∫ z, price e t z ∂coords (k+1) := by
  rw [polar k (price_cont _ _),polar k (price_cont _ _)]
  apply div_le_div_of_nonneg_right _ (area_pos _).le
  apply sub_nonneg.mp
  rw [← intervalIntegral.integral_sub
    ((show Continuous (fun z => density k z*price e t z) from (density_cont k).mul (price_cont e t)).intervalIntegrable _ _)
    ((show Continuous (fun z => density k z*price e 0 z) from (density_cont k).mul (price_cont e 0)).intervalIntegrable _ _)]
  simp_rw [← mul_sub]
  exact shift_nonneg k he he' ht

lemma lower_moment (k : ℕ) (he : 0≤e) (he' : e≤1) :
    e^2-1/((k:ℝ)+2) ≤ ∫ z,price e 0 z ∂coords k := by
  have hc : Continuous (fun z : ℝ => z^2) := by fun_prop
  rw [← second_moment,← show (∫ _ : ℝ,e^2 ∂coords k)=e^2 by simp,
    ← integral_sub (integrable_const _) (integrable_axis (coords_support _) hc)]
  apply integral_mono (integrable_axis (coords_support _) (by fun_prop))
    (integrable_axis (coords_support _) (price_cont _ _))
  intro z
  simp only [price,zero_pow (by decide : 2≠0),zero_mul,mul_zero,add_zero,mul_one,le_min_iff]
  constructor <;> nlinarith [sq_nonneg z]

end Sphere

end PL01.Family.Relative.OneQuery.Haar

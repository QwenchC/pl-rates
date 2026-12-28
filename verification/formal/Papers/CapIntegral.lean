import Papers.AreaBound
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}

open Submodule Sphere
variable {u v x y b w g : E} {F : Smooth E} {τ z c q : ℝ}

variable {K H J : Submodule ℝ E} {T S : Rot E}

open scoped Classical
variable {a s l : E} {t : ℝ}

variable {one : Bool} {Z : Memory E}

variable {i j : ℕ} {b₀ b₁ : ℝ}


def excess (k : ℕ) (e t : ℝ) := sin t^k*max 0 (e^2-sin t^2)
def core (k : ℕ) (e z : ℝ) := z^k*(e^2-z^2)
def tailCap (k : ℕ) (e : ℝ) := ∫ t in (0:ℝ)..arcsin e, core k e (sin t)

lemma core_cont (k : ℕ) (e : ℝ) : Continuous (core k e) := by unfold core;fun_prop

lemma symmetrical (k : ℕ) (e : ℝ) : (∫ t in (0:ℝ)..π,excess k e t) =
    2 * ∫ t in (0:ℝ)..π/2,excess k e t := by
  have hc : Continuous (excess k e) := by unfold excess;fun_prop
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π/2) (excess k e) π
  have he (t : ℝ) : excess k e (π-t)=excess k e t := by simp [excess]
  simp only [he,sub_zero,show π-π/2=π/2 by ring] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (π/2))
    (hc.intervalIntegrable _ _),← h,two_mul]

lemma core_range (he : 0≤e) (he' : e≤1) (ht : t ∈ Icc 0 (arcsin e)) :
    0 ≤ sin t ∧ sin t ≤ e ∧ √(1-e^2) ≤ cos t := by
  have h : t ≤ π/2 := ht.2.trans (arcsin_le_pi_div_two _)
  have hh := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ t by linarith [ht.1,pi_pos]) (arcsin_le_pi_div_two _) ht.2
  rw [sin_arcsin (by linarith) he'] at hh
  rw [← cos_arcsin]
  exact ⟨sin_nonneg_of_mem_Icc ⟨ht.1,by linarith [pi_pos]⟩,hh,
    cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [arcsin_le_pi_div_two e,pi_pos]) ht.2⟩

lemma support_cap (k : ℕ) (he : 0≤e) (he' : e≤1) :
    (∫ t in (0:ℝ)..π/2,excess k e t)=tailCap k e := by
  have hc : Continuous (excess k e) := by unfold excess;fun_prop
  have hb : (∫ t in arcsin e..π/2,excess k e t)=0 := by
    have hz : (∫ t in arcsin e..π/2,excess k e t)=∫ _ in arcsin e..π/2,(0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (arcsin_le_pi_div_two _)] at ht
      have h1 := sin_le_sin_of_le_of_le_pi_div_two
        (neg_nonpos.mpr (half_pos pi_pos).le |>.trans (arcsin_nonneg.mpr he)) ht.2 ht.1
      rw [sin_arcsin (by linarith) he'] at h1
      rw [excess,max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ he h1 2)),mul_zero]
    simp [hz]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (arcsin e))
    (hc.intervalIntegrable _ _),hb,add_zero,tailCap]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (arcsin_nonneg.mpr he)] at ht
  obtain ⟨h1,h2,_⟩ := core_range he he' ht
  rw [excess,max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ h1 h2 2))]
  rfl

lemma tail_identity (k : ℕ) (he : 0≤e) (he' : e≤1) :
    (e^2-L (k+3) e)*area (k+1)=2*tailCap (k+1) e := by
  rw [L_high,coord_integral _ (by fun_prop),sub_mul,div_mul_cancel₀ _ (area_pos _).ne',
    ← support_cap (k+1) he he',← symmetrical]
  have hi : Continuous (fun t => sin t^(k+1)*min (1-cos t^2) (e^2)) := by fun_prop
  unfold area
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun t => e^2*sin t^(k+1))).intervalIntegrable _ _)
      (hi.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [excess,← sin_sq]
  rcases le_total (sin t^2) (e^2) with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    ring
  rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h)]
  ring

end PL01.Family.Relative.OneQuery.Haar.Many

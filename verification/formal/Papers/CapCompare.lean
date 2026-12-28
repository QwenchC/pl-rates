import Papers.CapIntegral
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


def primitive (k : ℕ) (e : ℝ) := 2*e^(k+3)/(((k:ℝ)+1)*(k+3))

lemma core_exact (k : ℕ) (e : ℝ) : (∫ y in (0:ℝ)..e,core k e y)=primitive k e := by
  have h (y : ℝ) : core k e y=e^2*y^k-y^(k+2) := by unfold core;ring
  have hi (j : ℕ) : IntervalIntegrable (fun y : ℝ => y^j) volume 0 e :=
    (continuous_id.pow j).intervalIntegrable _ _
  simp_rw [h]
  rw [intervalIntegral.integral_sub ((hi _).const_mul _) (hi _),
    intervalIntegral.integral_const_mul,integral_pow,integral_pow,
    zero_pow (Nat.succ_ne_zero _),zero_pow (Nat.succ_ne_zero _),primitive]
  push_cast
  rw [show (k:ℝ)+2+1=k+3 by ring]
  field_simp
  ring

lemma weighted (k : ℕ) (he : 0≤e) (he' : e≤1) :
    (∫ t in (0:ℝ)..arcsin e, core k e (sin t)*cos t)=primitive k e := by
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=arcsin e)
    (fun t _ => hasDerivAt_sin t) continuous_cos.continuousOn (core_cont k e)
  rw [sin_zero,sin_arcsin (by linarith) he',core_exact] at h
  exact h

lemma compare_cap (k : ℕ) (he : 0≤e) (he' : e≤1) :
    √(1-e^2)*tailCap k e ≤ primitive k e ∧ primitive k e ≤ tailCap k e := by
  have hz (t : ℝ) (ht : t ∈ Icc 0 (arcsin e)) : 0≤core k e (sin t) := by
    obtain ⟨h1,h2,_⟩ := core_range he he' ht
    exact mul_nonneg (pow_nonneg h1 _) (sub_nonneg.mpr (pow_le_pow_left₀ h1 h2 2))
  have hi : Continuous (fun t => core k e (sin t)) := (core_cont k e).comp continuous_sin
  have h1 := arcsin_nonneg.mpr he
  rw [tailCap,← weighted k he he',← intervalIntegral.integral_const_mul]
  constructor
  · refine intervalIntegral.integral_mono_on h1 ?_ ?_ (fun t ht => ?_)
    · exact hi.intervalIntegrable _ _ |>.const_mul _
    · exact (hi.mul continuous_cos).intervalIntegrable _ _
    rw [mul_comm];exact mul_le_mul_of_nonneg_left (core_range he he' ht).2.2 (hz t ht)
  exact intervalIntegral.integral_mono_on h1 ((hi.mul continuous_cos).intervalIntegrable _ _)
    (hi.intervalIntegrable _ _) (fun t ht => mul_le_of_le_one_right (hz t ht) (cos_le_one _))

lemma scaled (k : ℕ) (he : 0≤e) (he' : e≤1) :
    let D := (e^2-L (k+3) e)*area (k+1)*(((k:ℝ)+2)*(k+4))
    4*e^(k+4) ≤ D ∧ √(1-e^2)*D ≤ 4*e^(k+4) := by
  dsimp only
  obtain ⟨h1,h2⟩ := compare_cap (k+1) he he'
  unfold primitive at h1 h2
  rw [Nat.cast_succ,show (k:ℝ)+1+1=k+2 by ring,show (k:ℝ)+1+3=k+4 by ring] at h1 h2
  rw [tail_identity k he he']
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)] at h2
  constructor <;> linarith only [h1,h2]

end PL01.Family.Relative.OneQuery.Haar.Many

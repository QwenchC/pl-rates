import Papers.UncertainAxis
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


def charge : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0 => signPrice
  | _+1 => Sphere.price

def L (d : ℕ) (e : ℝ) := if d<2 then 0 else ∫ z,charge (d-2) e 0 z ∂coords (d-2)

lemma charge_meas (k : ℕ) (e t : ℝ) : Measurable (charge k e t) := by
  cases k with
  | zero => exact sign_meas _ _
  | succ k => exact (Sphere.price_cont _ _).measurable

lemma charge_int (k : ℕ) (e t : ℝ) : Integrable (charge k e t) (coords k) := by
  cases k with
  | zero => exact sign_int _ _
  | succ k => exact integrable_axis (coords_support _) (Sphere.price_cont _ _)

lemma L_def (k : ℕ) (e : ℝ) : L (k+2) e=∫ z,charge k e 0 z ∂coords k := by
  simp [L]

lemma L_two (he : 0≤e) (he' : e≤1) : L 2 e=Ltwo e := planar_at_zero he he'

lemma L_high (k : ℕ) (e : ℝ) : L (k+3) e=∫ z,min (1-z^2) (e^2) ∂coords (k+1) := by
  rw [L_def (k+1)]
  simp [charge,Sphere.price]

lemma charge_zero (k : ℕ) (e : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) :
    0≤charge k e 0 z := by
  have hu : 0≤1-z^2 := by nlinarith [hz.1,hz.2]
  cases k with
  | zero => simp only [charge,signPrice];split <;> first | exact hu | exact le_rfl
  | succ k => simp [charge,Sphere.price,hu,sq_nonneg]

lemma L_nonneg (d : ℕ) (e : ℝ) : 0≤L d e := by
  unfold L
  split
  · exact le_rfl
  exact integral_nonneg_of_ae ((coords_support _).mono fun _ h => charge_zero _ _ h)

section
omit [MeasurableSpace E] [BorelSpace E]

lemma on_side (hd : finrank ℝ E=k+2) (hu : ‖u‖=1) (hx : ⟪x,u⟫=0) (hy : ⟪y,u⟫=0)
    (ht : 0<τ) (hq : 2*e^2+23*τ≤2*q^2)
    (hv : ‖y-x‖^2≤2*e^2+12*τ) (ha : |‖x‖^2-c|≤3*τ)
    (hz : ‖x‖^2=2*(1-z^2)) :
    ‖side k e τ c y-x‖^2 ≤ 2*charge k q 0 z+3*τ := by
  have hab := abs_le.mp ha
  unfold side
  by_cases h : 2*e^2+20*τ<c
  · rw [ite_eq_left h]
    cases k with
    | zero =>
      rw [ite_eq_left rfl]
      have h1 : ‖y-x‖<‖x‖ := by
        apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
        linarith only [h,hab.1,hv,ht]
      apply (sign_error hd hu hx hy h1 (by nlinarith) ha).trans
      have h2 : 0≤1-z^2 := by linarith only [hz,sq_nonneg ‖x‖]
      simp only [charge,signPrice]
      split <;> linarith only [h2]
    | succ k =>
      simp only [Nat.succ_ne_zero,ite_false,charge,Sphere.price,
        zero_pow (by decide : 2≠0),zero_mul,mul_zero,add_zero,mul_one]
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2),← min_add_add_right]
      exact le_min (by linarith only [hv,ht,h,hab.1,hz]) (by linarith only [hv,hq,ht])
  rw [ite_eq_right h,zero_sub,norm_neg]
  have h2 : 1-z^2≤q^2 := by linarith only [hz,hab.2,not_lt.mp h,hq]
  cases k with
  | zero =>
    simp only [charge,signPrice,zero_pow (by decide : 2≠0),
      zero_mul,mul_zero,add_zero,mul_one,ite_eq_left h2]
    linarith only [hz,ht]
  | succ k =>
    simp only [charge,Sphere.price,zero_pow (by decide : 2≠0),
      zero_mul,mul_zero,add_zero,mul_one,min_eq_left h2]
    linarith only [hz,ht]

end

end PL01.Family.Relative.OneQuery.Haar.Many

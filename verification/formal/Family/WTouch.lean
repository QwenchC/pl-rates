import Family.WArc
/-! The terminal strong support gives a quadratic price at every other step and error. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}

def minor (p r C η a b : ℝ) :=
  r^2+2*η*r*(b-C*a)+p*η*(a^2+b^2-2*C*a*b)

/-- A one-step witness with a global support at the terminal point.
    Its displacement has radius w times the initial gradient norm. -/
structure Touch (F : Smooth E) (p ℓ h w r C η : ℝ) (x y : E) : Prop where
  ad : Admissible F p ℓ
  start : 0<F.f x
  scale : 0<r
  update : y=x-h • F.g x+(w/r) • F.g y
  value : F.f y=r^2*F.f x
  lengths : ‖F.g y‖=r*‖F.g x‖
  angle : ⟪F.g y,F.g x⟫=r*C*‖F.g x‖^2
  energy : ‖F.g x‖^2=2*η*F.f x
  strong : ∀ u,F.f y+⟪F.g y,u-y⟫+p/2*‖u-y‖^2≤F.f u

/-- A lower supporting quadratic for all nonnegative step and relative error pairs. -/
structure Floor (p ℓ h w r C η : ℝ) : Prop where
  r0 : 0 ≤ r
  eta : η ∈ Icc p 1
  co : C ∈ Icc (-1) 1
  lower : ∀ k t : ℝ, 0≤k → 0≤t → minor p r C η (k-h) (k*t-w) ≤ factorSq p ℓ k t

namespace Touch
variable (J : Touch F p ℓ h w r C η x y)
include J

lemma fee : η ∈ Icc p 1 := by
  constructor
  · apply le_of_mul_le_mul_right _ J.start
    linarith only [J.energy,J.ad.pl x]
  apply le_of_mul_le_mul_right _ J.start
  linarith only [J.energy,F.descent J.ad.nn x]

lemma test (a b : ℝ) :
    minor p r C η a b * F.f x ≤ F.f (y + ((b/r) • F.g y - a • F.g x)) := by
  have hh := J.strong (y+((b/r) • F.g y-a • F.g x))
  rw [J.value,add_sub_cancel_left,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow (|a|),sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,J.angle,
    J.lengths,mul_pow r ‖F.g x‖,J.energy] at hh
  apply le_trans _ hh
  apply le_of_eq
  have hr := J.scale
  unfold minor
  field_simp
  ring

lemma bound (H : Valid p ℓ) (k t : ℝ) (hk : 0≤k) (ht : 0≤t) :
    minor p r C η (k-h) (k*t-w) ≤ factorSq p ℓ k t := by
  let u := (1/r) • F.g y
  have hu : ‖u‖ ≤ ‖F.g x‖ := by
    rw [show u=(1/r) • F.g y from rfl,norm_smul,Real.norm_eq_abs,J.lengths,
      abs_of_pos (one_div_pos.mpr J.scale),← mul_assoc,one_div_mul_cancel J.scale.ne',one_mul]
  have hy : Step F.g k t x (x-k • F.g x+(k*t) • u) :=
    (move_iff F.g ht).mpr ⟨u,hu,by rw [abs_of_nonneg hk]⟩
  have hh := (sharp H ht k).1 F J.ad.pl J.ad.lower J.ad.nn x _ hy
  apply le_of_mul_le_mul_right _ J.start
  apply le_trans _ hh
  have hv : x-k • F.g x+(k*t) • u=y+(((k*t-w)/r) • F.g y-(k-h) • F.g x) := by
    calc
      _ = (x-h • F.g x+(w/r) • F.g y)+(((k*t-w)/r) • F.g y-(k-h) • F.g x) := by
        unfold u
        simp only [div_eq_mul_inv]
        module
      _ = _ := by rw [← J.update]
  rw [hv]
  exact J.test _ _

lemma floor (H : Valid p ℓ) (hc : C ∈ Icc (-1) 1) : Floor p ℓ h w r C η :=
  ⟨J.scale.le,J.fee,hc,J.bound H⟩

end Touch
end Relative
end PL01.Family

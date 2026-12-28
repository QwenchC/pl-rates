import Papers.CutoffReflection
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

namespace Orbit
variable {U : Orbit p ℓ z S F}

namespace Profile
variable (D : Profile U)
include D

lemma early (ht : t∈Icc (-z) z) (hh : t≤0) :
    (z-t)*(level ℓ S z-level ℓ S (-z)) ≤ 2*z*(level ℓ S z-level ℓ S t) := by
  have h1 : 0≤ -t-t := by linarith only [hh]
  have h2 : 0≤z+t := by linarith only [ht.1]
  linear_combination (z+t)*(reflect (U:=U) ht hh)+(-t-t)*(D.flank ht hh)+(z+t)*(D.center ht hh)

lemma late (ht : t∈Icc (-z) z) :
    3/5*(z-t)*(level ℓ S z-level ℓ S (-z)) ≤ 2*z*(level ℓ S z-level ℓ S t) := by
  have h := sub_nonneg.mpr ht.2
  have h2 : 0≤z+t := by linarith only [ht.1]
  have h3 := D.later ht
  have hb := le_trans (mul_nonneg h (mul_nonneg (by norm_num) (D.nn ht))) h3
  linear_combination 3/5*(z-t)*(D.earlier ht)+(z+t)*h3+2/5*(z-t)*hb

lemma fraction (ht : t∈Icc (-z) z) {d : ℝ} (hs : Polys.Side (t/z) d) :
    d/5*(1-t/z)*(level ℓ S z-level ℓ S (-z)) ≤ 2*(level ℓ S z-level ℓ S t) := by
  have h := U.hz
  field_simp
  rcases hs with ⟨hl,rfl⟩|⟨_,rfl⟩
  · have hp : t≤0 := by simpa using (div_le_iff₀ h).mp hl
    linarith only [D.early ht hp]
  linarith only [D.late ht]

lemma envelope (ht : t∈Icc (-z) z) {d : ℝ} (hs : Polys.Side (t/z) d)
    (hr : S (-z)*(1+z^2)≤S z*(1-z^2)) :
    R ℓ t*S t*(1+z^2) ≤ R ℓ z*S z*(1+z^2-d/5*z^2*(1-t/z)) := by
  have h1 := D.fraction ht hs
  rw [level,level,level,R_even] at h1
  have h2 := mul_le_mul_of_nonneg_left hr (Rp U.lt U.right).le
  have h3 : 0≤d := by rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have h4 := sub_nonneg.mpr (show t/z≤1 from (div_le_iff₀ U.hz).mpr (by simpa using ht.2))
  linear_combination (1+z^2)/2*h1+d/10*(1-t/z)*h2
end Profile
end Orbit
end PL01.Family.PG.Transfer

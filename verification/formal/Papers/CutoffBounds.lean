import Papers.CutoffZone
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

namespace Cutoff
variable {u v d e g h j a b : ℝ}

lemma gamma_le (hl : ℓ<1) (ht : |t|<1) : gamma ℓ t≤1 := by
  rw [gamma,div_le_iff₀ (vp hl ht),one_mul]
  exact sqrt_le_sqrt (sub_le_sub_left (le_of_le_of_eq
    (mul_le_mul_of_nonneg_right hl.le (sq_nonneg t)) (one_mul _)) _)
lemma gs (hl : ℓ<1) (ht : |t|<1) : gamma ℓ t*n ℓ t=R ℓ t := by
  have he : n ℓ t=V ℓ t^2 := (vs hl ht).symm
  have := vp hl ht
  rw [he,gamma,R]
  field_simp
lemma R_le (hl : ℓ<1) (ht : |t|<1) : R ℓ t≤n ℓ t := by
  rw [← gs hl ht]
  exact mul_le_of_le_one_left (npos hl ht).le (gamma_le hl ht)
lemma gs_bound {L : Frame p ℓ} (D : L.Spot z) (hz : 0<z) :
    3/5≤gamma ℓ z := by
  have h1 := identity L.lt D.abs
  have he : xi ℓ z≤7/4 := (div_le_iff₀ (wpos D.abs)).mpr (by
    unfold w
    linarith only [D.corner hz])
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg (gamma ℓ z))
  nlinarith only [h1,hh,gp L.lt D.abs]

lemma R_sq (hl : ℓ<1) (ht : |t|<1) : R ℓ t^2=w t*n ℓ t := by
  rw [R,mul_pow,ws ht,vs hl ht]
  rfl
end Cutoff
end PL01.Family.PG.Transfer
